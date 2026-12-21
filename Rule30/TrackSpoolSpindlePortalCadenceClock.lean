import Rule30.TrackSpoolSpindlePortalCadence

/-!
Use the same transition with any ordinary row, including a
generated finite train or a fixed repeating eastern exterior.
Only the two incoming rays are needed for any instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Cadence

def Store (x : Row) (j : Int) (w : Nat) := ∀i : Nat,i<45 → x (j-↑i)=w.testBit i
def Holds (x : Row) (j : Int) (s : State) := Store x j (word s)
def Drives (x : Row) (j : Int) (u : Trace) :=
  ∀t : Nat,∀h : t<u.length,
    Ruler.frame x t (j+1)=u[t].bit ∧
    (Ruler.frame x t (j+1) || Ruler.frame x t (j+2))=u[t].opened
def Beats (x : Row) (j : Int) (n : Nat) :=
  ∀k,k<n → Drives (Ruler.frame x (15*k)) j pulse.reverse

variable {x y : Row} {j : Int} {w n : Nat} {p : Carry} {u v : Trace}

theorem Store.once (h : Store x j w) (d : Drives x j (p::u)) :
    Store (Ruler.frame x 1) j (Repeat.nextBits p w) := by
  have a := d 0 (by simp)
  rw [Ruler.origin,List.getElem_cons_zero] at a
  intro i l
  rw [HeadPilot.tick,Ruler.origin,←Repeat.next_ok,h i l,localRule]
  match i with
  | 0 =>
    rw [Int.natCast_zero,Int.sub_zero,a.2,fill]
  | 1 =>
    rw [show j-↑(1:Nat)+1=j-↑(0:Nat) by omega,show j-↑(1:Nat)+2=j+1 by omega,
      h 0 (by decide),a.1,fill]
  | i+2 =>
    rw [show j-↑(i+2:Nat)+1=j-↑(i+1:Nat) by omega,
      show j-↑(i+2:Nat)+2=j-↑i by omega,h _ (by omega),h _ (by omega),fill,push]

theorem Drives.drop (h : Drives x j (u++v)) :
    Drives x j u ∧ Drives (Ruler.frame x u.length) j v := by
  constructor
  · intro t e
    have r := h t (by simp;omega)
    rw [List.getElem_append_left e] at r
    exact r
  intro t e
  have r := h (u.length+t) (by simp;omega)
  rw [List.getElem_append_right (by omega),Ruler.add] at r
  simpa only [Nat.add_sub_cancel_left] using r

theorem stretch (u v : Trace) (w : Nat) : Repeat.manyBits (u++v) w=
    Repeat.manyBits u (Repeat.manyBits v w) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append,Repeat.manyBits,Repeat.manyBits,ih]

theorem Store.sweep (h : Store x j w) (d : Drives x j u) :
    Store (Ruler.frame x u.length) j (Repeat.manyBits u.reverse w) := by
  induction u generalizing x w with
  | nil => rw [List.length_nil,Ruler.origin];exact h
  | cons p u ih =>
    have d' := (Drives.drop (u:=[p]) (v:=u) d).2
    rw [List.length_cons,Nat.add_comm,Ruler.add,List.reverse_cons,stretch]
    exact ih (h.once d) d'

theorem Store.width (h : Store x j w) {z : Nat} (e : w%2^45=z) :
    Store x j z := by
  subst z
  intro k l
  rw [h k l,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]

theorem Drives.same (h : Drives x j u) (e : ∀i,j<i → y i=x i) :
    Drives y j u := by
  intro t l
  rw [Ruler.same (a:=j+1) (fun k u=>e k (by omega)) t _ (by omega),
    Ruler.same (a:=j+1) (fun k u=>e k (by omega)) t _ (by omega)]
  exact h t l

end Cadence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
