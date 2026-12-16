import Rule30.MovingReelSparkBelt

/-!
Both read cases have the same lower contact. In the upper six
sites the unmarked value is 18 and the written value is 42.
-/
namespace Rule30.MovingReel.Spark
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Cancel.Feedback
open Cascade (Ready Stamp Low Spaced gap layout reference pull mask)

variable {z : Row} {s n : Nat} {u v : Word} {a b r : Bool} {j : Int}

def Written (z : Row) (s : Nat) (a : Bool) :=
  a=true → s%11=6 ∧ mask s (run z s)=target true

theorem Port.mark (h : Port z s n (true::u) false) :
    Written z (done n) true := by
  intro _
  refine ⟨by rw [(dates _).2,(dates _).1];omega,?_⟩
  funext j
  rw [mask]
  split
  · rename_i l
    rw [periodic,Cancel.Feedback.low _ l,wall]
    apply Rotor.Front.Pair.Compass.Queue.Flare.same
    rw [(dates _).2,(dates _).1];omega
  rw [h.installed,Cascade.splice,if_neg (by omega),Cascade.reference_end
    (Nat.le_trans (Nat.le_add_right _ _) h.room),armed]

theorem Port.followed (count : a.toNat+u.count true=r.toNat)
    (h : Port z s n (u++v) a) (w : Written z s a) :
    ∃t,Port z t (n+u.length) v r ∧ Written z t r := by
  induction u generalizing n s a with
  | nil =>
    have e : a=r := by cases a <;> cases r <;> simp at count ⊢
    subst a;exact ⟨s,h,w⟩
  | cons b u ih =>
    rw [List.count_cons] at count
    rw [List.cons_append] at h
    rw [List.length_cons,show n+(u.length+1)=n+1+u.length by omega]
    cases b
    · exact ih (by simpa using count) h.skip w
    cases a
    · exact ih (by simp [Bool.toNat] at count ⊢;omega) h.write h.mark
    cases r <;> simp [Bool.toNat] at count <;> omega

def sample (a : Bool) : Row := fun j=>
  if j<6 then cell true 11 (8-j).toNat else (if a then 42 else 18 : Nat).testBit (j-6).toNat

theorem Port.contact (h : Port z s n (true::u) a) (w : Written z s a)
    (l : -22≤j) (e : j≤11) : run z (clock n) j=sample a j := by
  have m := h.room
  have b : s≤visit 0 (key n) := Nat.le_trans (Nat.le_add_right _ _) m
  rw [sample]
  split
  · rename_i q
    have hit : run z (clock n) j=run (feed 0 (key n)) (clock n) j := by
      cases a
      · exact h.low (by omega) (by rw [(dates n).2];omega) (by rw [(dates n).2];omega)
      have r : Ready 0 s (key n::slots (n+1) u) (run z s) := h.ready
      have g := r.ideal.low (k:=visit 0 (key n)-s) (by omega) j q
      rw [Nat.add_sub_of_le b,←(r.mount b).above (by unfold gap finish;omega),
        ←run_add,Nat.add_sub_of_le b] at g
      exact g
    have f := trace 0 (key n) (t:=clock n) (d:=11) (by decide) (by rfl) (8-j).toNat (by omega)
    rw [armed,show (19:Int)-↑(11:Nat)-↑(8-j).toNat=j by omega] at f
    exact hit.trans f
  rw [h.shadow (by omega) (by omega),baseline]
  cases a
  · rw [if_neg (by decide),←run_add,Nat.add_sub_of_le (by omega),periodic,
      Rotor.Front.Pair.Compass.Queue.Flare.same (j:=252+(j-6)) (by rw [(dates _).1];omega)]
    have f := (by decide +kernel : ∀i : Fin 6,bit (252+↑i.val)=(18:Nat).testBit i.val)
      ⟨(j-6).toNat,by omega⟩
    dsimp only at f
    rw [show (↑(j-6).toNat:Int)=j-6 by omega] at f
    exact f
  obtain ⟨r,g⟩ := w rfl
  rw [if_pos rfl,g]
  exact stableWord (by rw [(dates _).1] at *;omega) (by omega) e

theorem contact (count : u.count true=a.toNat) (v : Word) (l : -22≤j) (e : j≤11) :
    run (seed (u++true::v)) (clock u.length) j=sample a j := by
  obtain ⟨s,h,w⟩ := (start (u++true::v)).followed (u:=u) (v:=true::v) (r:=a)
    (by simpa using count) (by intro h;contradiction)
  rw [Nat.zero_add] at h
  exact h.contact w l e

end Rule30.MovingReel.Spark
