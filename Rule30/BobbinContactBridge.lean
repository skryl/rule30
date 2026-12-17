import Rule30.BobbinContactOrbit

/-! Even a different incoming west side cannot change what the receiver reads at the appointed tick. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

theorem bridge (h : Ahead n a b s y) (l : s≤arrival n)
    (p : pulse n a b s=(!(a && b))) :
    reports (splice n a b s y) (arrival n) ↔ y (bit n s)=true := by
  have o : bit n (arrival n)=0 := by unfold bit;omega
  have z := transport h l
  unfold pulse at p
  obtain ⟨e,f,u⟩ := arrived n a b
  rw [o,e,p] at z
  have m : splice n a b s y (arrival n) 0=(!y (bit n s)) := by
    rw [z];cases y (bit n s) <;> cases a <;> cases b <;> rfl
  have g : ∀ t,t<arrival n → ¬alarm.fires (splice n a b s y t) := by
    intro t v
    rw [Crossing.fires,unchanged h _ _ (by unfold bit;omega),
      unchanged h _ _ (by unfold bit;omega),unchanged h _ _ (by unfold bit;omega),
      ←Crossing.fires]
    exact prior _ _ _ v
  rw [reports,Crossing.fires,m,unchanged h _ _ (by rw [o];decide),
    unchanged h _ _ (by rw [o];decide),f,u]
  simp
  exact fun _ => g

theorem transfer (h : Ahead n a b s y) (l : s≤t) (p : pulse n a b s=pulse n a b t) :
    splice n a b s y t (bit n t)=y (bit n s) := by
  unfold pulse at p
  rw [transport h l,p]
  cases y (bit n s) <;> cases real n a b t (bit n t) <;> rfl

theorem late (a b : Bool) (l : m≤n)
    (h : Ahead n a b (write+16777216*m) y) :
    let s := write+16777216*m
    let t := read+16777216*m
    let z := splice n a b s y
    z t (bit n t)=y (bit n s) ∧
    (reports z (arrival n) ↔ y (bit n s)=true) := by
  obtain ⟨_,r,u,v⟩ := timing n
  obtain ⟨p,q,_⟩ := recurrence n a b m
  exact ⟨transfer h (by omega) (p.trans q.symm),
    bridge h (by unfold write;omega) p⟩

def mix (n : Nat) (a b c d : Bool) (s : Nat) : Row :=
  fun i => if i≤bit n s then real n c d s i else real n a b s i

theorem combine (n : Nat) (a b c d : Bool) :
    let z := splice n a b write (mix n a b c d write)
    z read (bit n read)=(!(c && d)) ∧ (reports z (arrival n) ↔ (c && d)=false) := by
  have h : Ahead n a b write (mix n a b c d write) := by
    intro i l
    rw [mix,if_neg (by omega)]
  have g : mix n a b c d write (bit n write)=(!(c && d)) := by
    rw [mix,if_pos (Int.le_refl _),(pair _ _ _).1]
  dsimp only
  rw [retold h,controls h (Or.inl rfl),g]
  cases c <;> cases d <;> decide

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
