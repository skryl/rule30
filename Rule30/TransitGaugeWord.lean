import Rule30.TransitGaugeOrder

/-!
A three-bit payload follows the first one in the east register.
While that count decreases its selector changes polarity on every
tick. Two ticks after arrival the raw selector occupies site 2.
-/
namespace Rule30.Transit.Gauge

def select (x : Row) (n : Nat) :=
  x (2+↑n) && (x (3+↑n) || x (4+↑n))

variable {x : Row} {m n : Nat}

private theorem selector (a b c : Bool) :
    (true && (localRule true a b || localRule a b c))=(!(a && (b || c))) := by
  decide +revert

theorem Holds.invert (h : Holds x m (n+1)) :
    select (step x) n=(!select x (n+1)) := by
  have lead : x (2+↑n)=true := by
    rw [h.right _ (by omega) (by omega),decide_eq_true (by omega)]
  have clear : x (1+↑n)=false := by
    rw [h.right _ (by omega) (by omega),decide_eq_false (by omega)]
  simp only [select,step]
  rw [show (2:Int)+↑n-1=1+↑n by omega,show (3:Int)+↑n-1=2+↑n by omega,
    show (4:Int)+↑n-1=3+↑n by omega,show (2:Int)+↑n+1=3+↑n by omega,
    show (3:Int)+↑n+1=4+↑n by omega,show (4:Int)+↑n+1=5+↑n by omega,
    show (2:Int)+↑(n+1:Nat)=3+↑n by omega,show (3:Int)+↑(n+1:Nat)=4+↑n by omega,
    show (4:Int)+↑(n+1:Nat)=5+↑n by omega,clear,lead]
  exact selector _ _ _

theorem Holds.emit (h : Holds x m 0) : run x 2 2=select x 0 := by
  have a : x 1=true := h.right.neighbor
  have tab (p q r : Bool) :
      localRule (localRule false true p) (localRule true p q) (localRule p q r)=
      (p && (q || r)) := by decide +revert
  change localRule (localRule (x 0) (x 1) (x 2))
     (localRule (x 1) (x 2) (x 3)) (localRule (x 2) (x 3) (x 4))=_
  rw [a,h.left.center]
  exact tab _ _ _

theorem Holds.transmit (h : Holds x m n) (u : n≤m) :
    run x (n+2) 2=(select x n ^^ decide (n%2=1)) := by
  induction n generalizing x m with
  | zero => simpa using h.emit
  | succ n ih =>
    have g := h.next (by omega)
    rw [show n+1-1=n by omega] at g
    rw [show n+1+2=1+(n+2) by omega,run_add,show run x 1=step x by rfl,ih g (by omega),h.invert]
    by_cases e : n%2=1
    · simp [e,show ¬(n+1)%2=1 by omega]
    simp [e,show (n+1)%2=1 by omega]

end Rule30.Transit.Gauge
