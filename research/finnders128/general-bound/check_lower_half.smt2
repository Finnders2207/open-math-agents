; An extremizer with 0 < d and 0 < k would satisfy all of these polynomial
; inequalities. Variables are real, masses are in units of n/10.
(set-logic QF_NRA)
(declare-const d Real)
(declare-const k Real)
(declare-const M Real)
(define-fun z () Real (- 2 d k))
(define-fun Bnum () Real (- (+ 2 (- d) (- (* d d)) (* (+ 1 (* 2 d)) k) (- (* k k))) (* z M)))
(define-fun Enum () Real (ite (> (* 2 k) (+ 1 d)) (* d (- (* 2 k) 1 d)) 0))
(assert (and (> d 0) (> k 0) (<= (+ d k) 1)))
; Outside-only fill, then the half containing the missing A side of the anchor.
(assert (>= (* z M) 2))
(assert (>= (* (- 2 d) (- (+ 3 d) M)) 2))
; Upper bound on every other lighter side (multiplied by k).
(assert (>= Bnum 0))
; Only the case with anchor lighter side exceeding the omission needs checking.
(assert (> M (+ 1 (* 2 d))))
; Two independent upper bounds on outside cost, each multiplied by k.
(assert (>= (+ (* k M (- M 1 (* 2 d))) (* (+ k Enum) (- (+ 3 d) k M))) (* 2 k)))
(assert (>= (+ (* k M (- M 1 (* 2 d))) (* Bnum (- (+ 3 d k) M))) (* 2 k)))
(check-sat)
