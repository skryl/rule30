import Rule30.DoubleTapeQuadFlashRun
import Rule30.DoubleTapeQuadGateAvoid

/-!
The same finite patch tests the X request, Y response, and all
intermediate borrow labels. No extra arithmetic byte is required.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
open Arithmetic Two.Feedback
set_option Elab.async false

def erase (n : Nat) := 9170*n+3330

theorem terminal {p : Stream} (h : Regular p) (n : Nat) (s : State) :
    let y := run (input p n s) (erase n)
    Three.Down y Three.Finish.last ∧ ∃ q,Three.Mode y q := by
  obtain ⟨_,a,b⟩ := (done (execute h s (Nat.le_refl n))).finish
  dsimp only
  rw [erase,run_add]
  exact ⟨a,_,b⟩

theorem blank (p : Stream) (n : Nat) (s : State) {j : Int} (hi : 33≤j) :
    input p n s j=false := by rw [input,if_neg (by omega),Quad.blank _ _ hi]

def code (p : List Bool → Stream) (n : List Bool → Nat) (s : List Bool → State) :=
  Seal.encode 33 (fun w => input (p w) (n w) (s w)) (fun w => erase (n w))

theorem encoded (p : List Bool → Stream) (n : List Bool → Nat) (s : List Bool → State)
    (w : List Bool) (h : Regular (p w)) :
    (code p n s).row w=input (p w) (n w) (s w) :=
  Seal.physical w (fun _ => blank _ _ _) (terminal h _ _)

theorem specified (p : List Bool → Stream) (n : List Bool → Nat) (s : List Bool → State)
    (w : List Bool) (h : Regular (p w)) (q : State) (t : Nat) :
    (alarm q).fires (run ((code p n s).row w) t) ↔
      ∃ i, i<n w ∧ t=date i ∧ Stream.state (p w) (s w) (i+1)=q := by
  rw [encoded _ _ _ w h]
  exact report h _ _ _ _

theorem linear (p : List Bool → Stream) (n : List Bool → Nat) (s : List Bool → State)
    (w : List Bool) :
    let t := erase (n w)
    let a := ((code p n s).data w).length
    51*t/5+6137≤a ∧ a≤51*t/5+6218 := by
  simp only [code,Seal.encode,List.length_ofFn]
  exact Report.linear _

def word (u : Job) (s : State) := input u.script u.n s
def line (u : Job) := channel u.script u.n

theorem constant (u : Job) : Regular u.script := by
  intro i
  have e := u.period i
  unfold Loop.period at e
  omega

theorem loaded (u : Job) (s : State) : (line u).Ready 0 (word u s) s := ready u.script u.n s

theorem physical (u : Job) (s : State) : u.Trace (line u) (word u s) s :=
  (Job.execute (loaded u s) u.prepared).1

theorem observed (u : Job) (s q : State) (t : Nat) :
    (alarm q).fires (run (word u s) t) ↔
      ∃ i, i<u.n ∧ t=date i ∧ Gate.live u s (i+1)=q := by
  rw [word,report (constant u)]
  apply exists_congr
  intro i
  by_cases l : i<u.n
  · rw [Gate.at_boundary u s l]
  simp only [l,false_and]

theorem byte (u : Job) (s q : State) {i : Nat} (l : i<u.n) :
    (alarm q).fires (run (word u s) (date i)) ↔ Gate.live u s (i+1)=q := by
  rw [←Gate.at_boundary u s l]
  exact (display (constant u) s l).read

theorem request (u : Job) (q : State) :
    (alarm q).fires (run (word u 3) (date u.x.more)) ↔ min u.x.amount 3=q.val := by
  have l : u.x.more<u.n := by unfold Job.n Arithmetic.Bank.n;omega
  rw [byte u 3 q l,←Gate.at_boundary u 3 l]
  change Stream.state u.script 3 u.x.n=q ↔ _
  rw [Gate.first u 3 (Nat.le_refl u.x.n)]
  change u.request 3=q ↔ _
  rw [Fin.ext_iff,Job.request,u.x.initial]

theorem answer (u : Job) (s q : State) :
    (alarm q).fires (run (word u s) (date (u.n-1))) ↔ u.result s=q := by
  have l : 0<u.n := by unfold Job.n Arithmetic.Bank.n;omega
  rw [byte u s q (by omega),Nat.sub_add_cancel l,←Gate.at_boundary u s (Nat.le_refl _),
    Job.n,Gate.second u s (Nat.le_refl _)]
  rfl

theorem enough (u : Job) :
    (alarm 3).fires (run (word u 3) (date (u.n-1))) ↔ min u.x.amount 3≤u.y.amount := by
  rw [answer,u.enough]

theorem pulses {u : Job} (a : u.x.amount=2) (b : u.y.amount=1) (t : Nat) :
    (alarm 2).fires (run (word u 3) t) ↔ ∃ i,i<u.n ∧ t=date i := by
  rw [observed]
  constructor
  · rintro ⟨i,l,d,_⟩;exact ⟨i,l,d⟩
  rintro ⟨i,l,d⟩;exact ⟨i,l,d,Gate.plateau a b (by omega) l⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad.Flash
