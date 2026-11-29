"""Upper and lower rational bounds on the cut moments inside one closed rectangle."""
from fractions import Fraction as F
from math import isqrt


def sqrt_upper(value):
    assert value >= 0
    scale = 10**9
    numerator = value.numerator * scale**2
    floor = isqrt(numerator // value.denominator)
    return F(floor + (floor**2 * value.denominator < numerator), scale)


def excludes(left, right, j_lo, j_hi, target, budget, density, degree_limit=None, use_nonneighbors=False, use_degree_excess=False, use_sorted_neighbors=False):
    cap_degree=F(9,16)-8*target
    if degree_limit is not None:
        cap_degree = min(cap_degree, degree_limit)
    assert F(1,4)<=cap_degree<=F(3,8)
    a_lo, a_hi = 1 - right, 1 - left
    if a_lo <= 0:
        return False
    b_lo, b_hi = 1 / (2 * right), 1 / (2 * left)
    m_lo, m_hi = 2 * left - 1, 2 * right - 1
    cross_lo, cross_hi = b_hi**2 * m_lo, b_lo**2 * m_hi
    baseline = left * budget - j_lo + a_hi * density / 2
    if baseline + a_hi**2 * j_hi <= target:
        return True
    p_lo, p_hi = 8 * left**2 * j_lo, 8 * right**2 * j_hi
    delta = 4 * right**2 * (m_hi * j_hi - target) / a_lo
    if delta <= 0:
        return True
    if p_lo <= a_hi:
        return False
    denom = 1 - (p_hi * a_hi / (4 * left) + delta / (4 * left**2)) / (p_lo - a_hi)
    if use_degree_excess:
        from degree_excess import coefficient
        internal_cap = cap_degree/(2*b_lo) if use_sorted_neighbors else None
        denom = max(denom, 1-coefficient(a_hi,p_lo,p_hi,delta,internal_cap))
    if denom <= 0:
        return False
    variance = p_hi * delta / denom
    sigma = sqrt_upper(variance)
    psi_hi = min(m_hi, (density / 2 - j_lo) / b_lo**2)
    repair = (psi_hi + a_hi * p_hi / 2) / left * a_hi**2 / (4 * p_lo**2 * (p_lo - a_hi))
    psi_lo = max(0, (target - budget + j_lo - a_hi**2 * j_hi) / (a_hi * b_hi**2))
    if psi_lo >= m_hi:
        return True
    tilt = min(F(1), a_lo / (m_hi - psi_lo), left / m_hi)

    # Each field psi + gamma*d lies between zero and the total degree cap.
    cap = cap_degree / b_lo
    norm = min(F(1,2), sqrt_upper(p_hi / 2))
    tilts = []
    for gamma in (F(0), F(1,2), F(1)):
        field_hi = min(cap, m_hi + gamma * cap / 2)
        field_lo = psi_lo + gamma * p_lo
        if field_lo > field_hi:
            return True
        mean_hi = min(field_hi, psi_hi + gamma * p_hi)
        step = left / mean_hi
        if field_lo < field_hi:
            step = min(step, a_lo / (field_hi - field_lo))
        if step > 0 and step * norm < 1:
            tilts.append((gamma, step))

    def moments(base):
        excess = base + a_hi**2 * j_hi - target
        if excess <= 0:
            return None
        gap = target - base - b_hi**2 * repair * variance
        cov_lo = (gap * p_lo / (a_hi * b_hi**2) if gap >= 0
                  else gap * p_hi / (a_lo * b_lo**2))
        field_var = (excess / b_lo**2 - tilt * min(a_lo * cov_lo, a_hi * cov_lo))
        field_var /= tilt * (1 - tilt / 4)
        for gamma, step in tilts:
            cov_coef = a_lo + gamma - step * norm * gamma
            assert cov_coef >= 0
            cov_term = (cov_coef if cov_lo >= 0 else a_hi + gamma - step * norm * gamma) * cov_lo
            var_coef = a_lo * gamma - step * norm * gamma**2 / 2
            numerator = excess / (b_lo**2 * step) - cov_term - min(0, var_coef * variance)
            field_var = min(field_var, numerator / (1 - step * norm / 2))
        if field_var < 0 or cov_lo > sqrt_upper(variance * field_var):
            return None
        slack = b_hi**2 * (repair * variance + a_hi / p_lo * sqrt_upper(variance * field_var))
        return cov_lo, field_var, slack

    first = moments(baseline)
    if first is None:
        return True
    slack = first[2]
    low = max(F(0), (target - slack - budget + j_lo) / (a_hi * cross_hi))
    high = min(F(1), (density / 2 - j_lo - target + slack) / (left * cross_lo))
    max_row = F(1, 2) + sigma / (2 * p_lo)
    high = min(high, max_row)
    if low > high:
        return True

    def cross_interval(u, v, depth):
        base = min(baseline, budget - j_lo + a_hi * cross_hi * v,
                   density / 2 - j_lo - left * cross_lo * u)
        def q_interval(qmin,qmax,rank):
            this_base = min(base,qmax+a_hi*cross_hi*v)
            estimate = moments(this_base)
            if estimate is None:
                return True
            cov_lo, field_var, slack = estimate
            # Failure of the root-nonneighbor half bounds W+rZ as well as the cost.
            available = 1 - cap_degree/b_lo
            if use_nonneighbors and available >= a_hi and v < 1:
                rate = a_hi/available
                base_gap = this_base-target
                gap = base_gap/(b_lo**2*a_lo) if base_gap >= 0 else base_gap/(b_hi**2*a_hi)
                raw = max(gap*(1-u),gap*(1-v)) + rate*max(p_lo*(1-2*u),p_hi*(1-2*u))/2
                ceiling = max(m_lo*raw,m_hi*raw)
                center = rate*variance/2
                radius2 = center**2 + variance*ceiling
                if radius2 < 0:
                    return True
                cov_lo = max(cov_lo,-center-sqrt_upper(radius2))
                field_var = min(field_var,ceiling-rate*cov_lo)
                if field_var < 0 or cov_lo > sqrt_upper(variance*field_var):
                    return True
                slack = min(slack,b_hi**2*(repair*variance+a_hi/p_lo*sqrt_upper(variance*field_var)))
            scaled_cov = min(cov_lo / m_lo, cov_lo / m_hi)
            missing = max(p_lo * (1 - 2*u), p_hi * (1 - 2*u)) - 2 * scaled_cov
            if missing < 0:
                return True
            clip = sigma * (1 + delta / (2 * p_lo))
            direct = p_lo * max(0, 1 - 2 * missing / p_lo)**2
            walks = p_lo * max(0, 1 - 4 * missing / p_lo)**2
            gram_square = direct + max(0, walks - clip)
            anti = max(0, p_lo - 2 * missing)
            fourth = min(p_hi**3 + (2*p_hi+norm)*variance, (p_hi**2+variance)/2, p_hi**2/2)
            q_lower = max(qmin,target-slack-a_hi*cross_hi*v)
            alternate = max(0,p_lo*q_lower - (1-b_lo)*(cap_degree/2)*missing)
            incidence = max(0,p_lo*u + scaled_cov)
            fourth = min(fourth, (p_hi*(min(density/2,qmax+j_hi+cross_hi*v)-4*target)-2*cross_lo*incidence**2/(1-u)-alternate)/b_lo**2)
            if fourth<=0:return True
            gram_square = max(gram_square, anti**2/p_hi + anti**4/fourth)
            def gram_case(gram_floor, fourth_root):
                positive_excess = min(sigma / (2 * p_lo),
                                      max(0, sigma * fourth_root / 2 - scaled_cov) / (2 * p_lo))
                if F(1,2) - u + positive_excess < 0:
                    return True
                col_rms = sqrt_upper(max((1 - 2*u)**2, (1 - 2*v)**2) + 4 * field_var / m_lo**2)
                correction = (1 - 2*u + 4 * positive_excess) * col_rms
                kernel = max(0, (max(gram_square, gram_floor) - correction) / 2)
                q_lo = max(qmin,target - slack - a_hi * cross_hi * v)
                saved_x = max(0, q_lo - (1 - b_lo) * (cap_degree/2) * (F(1,2) - u + positive_excess))
                # The union of the two endpoint neighborhoods of an X edge is disjoint.
                # Its uncovered Y mass is tested against the nearly regular Y degrees.
                retained = 1 - sigma / (2 * p_lo)
                if retained >= 0:
                    edge_saved = retained * max(0, q_lo) - (1-b_lo) * (cap_degree/4) * missing / p_lo
                    saved_x = max(saved_x, edge_saved)
                saved_y = b_lo**2 * max(0, p_lo * u + scaled_cov)
                if saved_x + saved_y > cross_hi / 2 * max(0, v - kernel):
                    return True
                # A second cut of imbalance h itself supplies two fractional halves.
                cross_cost = cross_hi / 2 * max(0, v - kernel)
                q_hi = min(qmax,budget - j_lo, density / 2 - j_lo - cross_lo * u)
                if q_hi < 0:
                    return True
                loss_x = min(q_hi, (1-b_lo) * (cap_degree/2) * (F(1,2) - u + positive_excess),
                             (1-b_lo) * (cap_degree/4) * missing / p_lo + sigma * q_hi / (2 * p_lo))
                new_cost = loss_x + b_hi**2 * missing / 2 + cross_cost
                mean_h = (1-b_lo) * col_rms / 2 + b_hi * (F(1,2) - u + 2 * positive_excess)
                for parts in (8,12,16):
                    gain = (8*target - (1-F(parts-1,parts**2))/parts)/(parts-1)
                    if gain<=0:continue
                    slope = max(0, density - 8*target - gain/2 + gain/(4*parts))
                    curve = 8*target - gain/(4*parts)
                    assert curve>0
                    worst_h=min(mean_h,slope/(2*curve))
                    floor=2*target-gain/(16*parts)-slope*worst_h+curve*worst_h**2
                    if new_cost<=floor:return True
                slope = max(0, density - 8*target)
                worst_h = min(mean_h, slope / (16*target))
                if new_cost <= 2*target - slope*worst_h + 8*target*worst_h**2:
                    return True
                return False
    
            # If G=E F^2 <= t^4, the row covariance has mean absolute value
            # at most sigma*t/2 by the Hilbert-Schmidt operator bound.
            thresholds = (F(4,5), F(9,10), F(1))
            lower = gram_square
            for fourth_root in thresholds:
                upper = fourth_root**4
                if lower <= upper:
                    if not gram_case(lower, fourth_root):
                        break
                    lower = upper
            else:
                return True
            if rank<=0:return False
            m=(qmin+qmax)/2
            return q_interval(qmin,m,rank-1) and q_interval(m,qmax,rank-1)
        qmin=max(0,target-first[2]-a_hi*cross_hi*v)
        qmax=min(budget-j_lo,density/2-j_lo-cross_lo*u)
        if qmin>qmax or q_interval(qmin,qmax,5):return True
        if depth == 0:
            return False
        mid = (u + v) / 2
        return cross_interval(u, mid, depth - 1) and cross_interval(mid, v, depth - 1)

    return cross_interval(low, high, 8)
