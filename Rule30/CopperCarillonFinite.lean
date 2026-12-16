import Rule30.CopperCarillonTiming

/-! Finite measured prefixes suffice to capture any prescribed number of post-lock recurrences. The east is unrestricted. -/
namespace Rule30.Copper.Carillon
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Track.Latch (Emitter read Alarm)

set_option Elab.async false

def clip (s : Stream) (n : Nat) : Stream := fun i => if i<n then s i else false

variable (s : Stream) (n : Nat) (e : Row)

theorem right {i : Int} (h : 2<i) : start s e i=e i := by
  rw [start,install,assign,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem exterior : Exterior (clip s n) := by
  apply periodic (k:=n)
  intro j g
  rw [clip,clip,if_neg (by omega),if_neg (by omega)]

theorem clipped (j : Nat) : hit (clip s n) j ↔ hit s j ∧ j+20<n := by
  by_cases d : j+20<n
  · have r (i : Nat) (b : i≤j+20) : clip s n i=s i := if_pos (by omega)
    rw [hit,Alarm,hit,Alarm,r _ (by omega),r _ (by omega),r _ (by omega),r _ (by omega),
      r _ (by omega),and_iff_left d]
  have b : clip s n (j+20)=false := if_neg d
  simp [hit,Alarm,b,d]

theorem last (t : Nat) :
    listen (start (clip s n) e) t ↔ ∃j,hit s j ∧ j+20<n ∧ t=date j := by
  rw [exact]
  simp only [clipped,and_assoc]

variable {P v : Word} {s : Stream} {H : Prop}

theorem samples (h : Emitter P v H) (f : Feeds P v s) {j : Nat} (l : Locked P v j)
    (t : Nat) (r : date j≤t) :
    listen (start (clip s n) e) t ↔ ∃i,j+40*i+20<n ∧ t=date j+530800*i := by
  rw [last]
  constructor
  · rintro ⟨k,w,b,rfl⟩
    rw [clock,clock] at r
    have u := (precise h f l (k-j)).mp (by rw [Nat.add_sub_of_le (by omega)];exact w)
    exact ⟨(k-j)/40,by omega,by rw [clock,clock];omega⟩
  rintro ⟨i,b,rfl⟩
  exact ⟨j+40*i,(precise h f l _).mpr (by omega),b,by rw [clock,clock];omega⟩

theorem clean (h : Emitter P v H) (f : sound P v s) {t : Nat}
    (a : listen (start (clip s n) e) t) : H := by
  apply authentic h _ e a
  intro j u
  rw [clip] at u
  split at u
  · exact f _ u
  contradiction

end Rule30.Copper.Carillon
