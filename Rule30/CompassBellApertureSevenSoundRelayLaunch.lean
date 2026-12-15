import Rule30.CompassBellApertureSevenSoundRelayCausal

/-! Two installations differing in just one controller command
have a particularly sharp comparison if the high half-rows
match at the first contact. At the differing command launch,
their complete rows differ on exactly the one query cell. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
open Rule30.Two.Feedback.Five (eval load)
open Routing.Op (Pins)
open SparseTag (Bits)

def board (x : Row) (t n j : Nat) : Row := fun i =>
  run x (t+39*j) (i+(zero t n-18*↑j))

private theorem stored (u v w : Bits) (a : Row) :
    Pins (load (u++v) a) (57*u.length) (load (u++w) a) := by
  induction u with
  | nil => intro i l g;simp at l;omega
  | cons b u ih =>
    rw [List.length_cons,List.cons_append,List.cons_append,show 57*(u.length+1)=
      19*(Rule30.Two.Feedback.Five.commands b).length+57*u.length by
        rw [show (Rule30.Two.Feedback.Five.commands b).length=3 from rfl];omega]
    exact Rule30.Two.Feedback.Control.Dense.pins (Rule30.Two.Feedback.Five.safe b) ih

variable {x y : Row} {t n : Nat} {u v w : Bits}

theorem launch (h : Ready x t (u++v)) (l : (u++v).length=n) :
    Rule30.Two.Feedback.Five.Live (board x t n u.length) v (release.load (answer t n))
      (eval u (initial (run x t (pin t n)))) := by
  let r : Row := fun i => run x t (i- -zero t n)
  have p : pins r (u++v) (answer t n) := by
    intro i a
    unfold r
    rw [h _ (by rw [l];unfold pin;omega),target,l,show i- -zero t n-zero t n=i by omega]
  have q := (start p).execute
  have e : Recurrent.frame r (3*u.length)=board x t n u.length := by
    funext i
    unfold Recurrent.frame r
    rw [Recurrent.translate,←run_add,board]
    congr 1 <;> omega
  rwa [e,show r 7=run x t (pin t n) by unfold r pin;congr 1;omega] at q

theorem together (h : Ready x t (u++v)) (g : Ready y t (u++w))
    (l : (u++v).length=n) (m : (u++w).length=n)
    (e : ∀i≥pin t n,run x t i=run y t i) :
    ∀ i≥0,board x t n u.length i=board y t n u.length i := by
  have high : ∀ i≥zero t n-57*↑u.length,run x t i=run y t i := by
    intro i b
    by_cases j : i<pin t n
    · rw [h _ (by rwa [l]),g _ (by rwa [m]),target,target,l,m,prep,prep]
      split
      · exact stored u v w _ _ (by omega) (by omega)
      rfl
    exact e _ (by omega)
  intro i a
  have f := Ruler.same high (39*u.length) (i+(zero t n-57*↑u.length)) (by omega)
  rwa [Ruler.frame,Ruler.frame,←run_add,←run_add,
    show i+(zero t n-57*↑u.length)+↑(39*u.length:Nat)=i+(zero t n-18*↑u.length) by omega] at f

theorem swapped {b : Bool} (h : Ready x t (u++b::v)) (g : Ready y t (u++(!b)::v))
    (l : (u++b::v).length=n) (e : ∀i≥pin t n,run x t i=run y t i) :
    run y (t+39*u.length)=Recurrent.toggle (run x (t+39*u.length)) (wire t n u.length) := by
  have m : (u++(!b)::v).length=n := by simpa using l
  have upper := together h g l m e
  have low := (launch g m).base.trans (launch h l).reverse.base.symm
  funext i
  let j := i-(zero t n-18*↑u.length)
  by_cases a : j<0
  · have f := low j a
    rw [Recurrent.toggle,board,board,show j+(zero t n-18*↑u.length)=i by unfold j;omega] at f
    rw [Recurrent.toggle,f,wire]
    split <;> split <;> first | rfl | unfold j at *;omega
  have f := upper j (by omega)
  rw [board,board,show j+(zero t n-18*↑u.length)=i by unfold j;omega] at f
  rw [Recurrent.toggle,if_neg (by unfold wire;unfold j at a;omega),f]

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate
