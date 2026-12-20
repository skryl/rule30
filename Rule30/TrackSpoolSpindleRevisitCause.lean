import Rule30.TrackSpoolSpindleRevisitRun

/-!
Two distinct one-site diagnostic interventions. The early control
determines whether to rewrite the letter. The late answer determines
the next letter, with the control unaltered. Each edit produces a
complete future computation with the same clock and positions.
-/
namespace Rule30.TrackSpool.Spindle.Revisit
open HiddenTile (Strip)
open HiddenTile.Cascade (set edit)
open Ruler (frame)
set_option maxHeartbeats 5200000
set_option maxRecDepth 5000

def select (x : Row) (j : Int) (d : Bool) := set (frame x 1) (j+21) (!d)
def write (x : Row) (j : Int) (b : Bool) := set (frame x 1534) (j+7) b

variable {x y : Row} {j : Int} {a c : Bool} {r : Nat}

theorem Clock.resume (h : Clock x j) (f : ∀i,j+23≤i → y i=frame x r i)
    (s : Strip y j 23 (word a c r)) (k : Nat) :
    Strip (frame y k) j 23 (word a c (r+k)) := by
  induction k with
  | zero => rw [Ruler.origin,Nat.add_zero];exact s
  | succ k ih =>
    have m : Strip (frame y k) (j+23) 2 (tone (r+k)) := by
      intro i l
      rw [Ruler.same f k _ (by omega),←Ruler.add]
      exact h _ _ l
    have u : Strip (frame y k) (j+23-↑(23:Nat)) 23 (word a c (r+k)) := by
      rw [show j+23-↑(23:Nat)=j by omega]
      exact ih
    have b (t : Nat) : word a c t<2^23 := by
      cases t
      · exact (casesAll a c).1
      exact Nat.mod_lt _ (by decide)
    have z := HiddenTile.Pace.join u m (b _)
    rw [show j+23-↑(23:Nat)=j by omega] at z
    rw [←Nat.add_assoc]
    exact z.next.trim (by decide) rfl

theorem Clock.restore (h : Clock x j) (f : ∀i,j+23≤i → y i=frame x r i)
    (s : Strip y j 23 (word a c r)) (l : r≤1536) :
    Live (frame y (1536-r)) j (update a c) c := by
  have g := h.resume f s (1536-r)
  rw [Nat.add_sub_of_le l,(casesAll a c).2.2.2.2.2.2] at g
  refine ⟨?_,g⟩
  apply (h.later (t:=1536) (by decide)).same
  intro i u
  have z := Ruler.same f (1536-r) i u
  rw [←Ruler.add,Nat.add_sub_of_le l] at z
  exact z.symm

theorem Live.select (h : Live x j a c) (d : Bool) :
    let y := Revisit.select x j d
    frame x 1 (j+21)=(!c) ∧ y (j+21)=(!d) ∧
    (∀i,i≠j+21 → y i=frame x 1 i) ∧
    paper (frame y 1131) (j+8) 8=input d ∧
    Live (frame y 1535) j (update a d) d := by
  have f : ∀i,j+23≤i → Revisit.select x j d i=frame x 1 i :=
    fun i l => if_neg (by omega)
  have s := edit (h.layer 1) 21 (!d)
  rw [show word a c 1=Revisit.control a c by rfl,editControl] at s
  have z := h.1.resume (a:=a) (c:=d) f s 1131
  have v : X (frame (Revisit.select x j d) 1131) (j+8) d := by
    intro i l
    rw [show j+8+↑i=j+↑(8+i:Nat) by omega,z _ (by omega),
      ←(casesAll a d).2.2.2.2.1,show 256=2^8 by rfl,Nat.testBit_mod_two_pow,
      decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight]
  have g := h.1.restore (a:=a) (c:=d) f s (by decide)
  rw [show 1536-1=1535 by decide] at g
  exact ⟨h.shows.2.1,if_pos rfl,fun _ l => if_neg l,v.literal,g⟩

theorem Live.write (h : Live x j a c) (b : Bool) :
    let y := Revisit.write x j b
    frame x 1534 (j+7)=update a c ∧ y (j+7)=b ∧
    (∀i,i≠j+7 → y i=frame x 1534 i) ∧
    Live (frame y 2) j b c := by
  have f : ∀i,j+23≤i → Revisit.write x j b i=frame x 1534 i :=
    fun i l => if_neg (by omega)
  have e : update (update b c) c=b := by cases b <;> cases c <;> rfl
  have s := edit (h.layer 1534) 7 b
  have t := editAnswer a c (update b c)
  rw [e] at t
  rw [show word a c 1534=answer a c by rfl,t] at s
  have v := h.1.restore (a:=update b c) (c:=c) f s (by decide)
  rw [e] at v
  exact ⟨h.shows.2.2.2.1,if_pos rfl,fun _ l => if_neg l,v⟩

end Rule30.TrackSpool.Spindle.Revisit
