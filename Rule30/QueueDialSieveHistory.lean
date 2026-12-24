import Rule30.QueueDialSieveGate

/-! History changes only on a pulse. Slot zero of past is the most
recent previous pulse. Slot zero of now is the current pulse. Only
indices zero through twelve are used in the filters. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
open Pulse (Word)
open Gong (release)
open Ripple (layer network wait label Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def nowSlot (c : Light) (z : Stream) : Stream
  | 0 => c
  | i+1 => z i

def past (f : Stream) : Nat → Stream
  | 0 => fun _ => none
  | t+1 => if f t=none then past f t else nowSlot (f t) (past f t)

def now (f : Stream) (t : Nat) := nowSlot (f t) (past f t)

def row (q : Nat) := wire (layer root q)

theorem stable (f : Stream) (a b : Nat) (g : a≤b)
    (l : ∀t,a≤t → t<b → f t=none) : past f b=past f a := by
  induction b with
  | zero => rw [show a=0 by omega]
  | succ b ih =>
    by_cases e : a=b+1
    · rw [e]
    rw [past,if_pos (l b (by omega) (by omega))]
    exact ih (by omega) (fun t u v => l t u (by omega))

theorem seen (q a : Nat) : row q (Ripple.date q a)=value q a := by
  rw [row,wire,Ripple.current (network q),value]

theorem joined (q a : Nat) : nowSlot (value q a) (view q (a-1))=view q a := by
  funext i
  cases i with
  | zero => rfl
  | succ i => rw [nowSlot,view,view,show a-1-i=a-(i+1) by omega]

theorem memory (q a : Nat) :
    past (row q) (Ripple.date q a)=view q (a-1) := by
  induction a with
  | zero =>
    have h := (Ripple.order q 0 1).mpr (by decide)
    rw [stable (row q) 0 (Ripple.date q 0) (Nat.zero_le _) (fun t _ l =>
      (gap _).mpr (Ripple.early (network q) t (by omega)))]
    funext i
    simp [past,view,value,Ripple.blank,bit]
  | succ a ih =>
    have h := (Ripple.order q a (a+1)).mpr (by omega)
    rw [stable (row q) (Ripple.date q a+1) (Ripple.date q (a+1)) (by omega) (fun t l k =>
      (gap _).mpr (Ripple.between (network q) a t (by omega) k)),past,seen,ih,
      show a+1-1=a by omega]
    by_cases e : a=0
    · subst a;rw [if_pos ((absent q 0).mpr rfl)]
    rw [if_neg (fun g => e ((absent _ _).mp g)),joined]

theorem current (q a : Nat) :
    now (row q) (Ripple.date q a)=view q a := by rw [now,seen,memory,joined]

theorem historyAt (s q : Nat) (p : 0<s) :
    past (row q) (6*s+q)=view q (Ridge.prior s q) := by
  obtain ⟨h,l⟩ := Ridge.slot s q p
  rw [←stable (row q) _ _ l (fun t a b =>
    (gap _).mpr (Ripple.between (network q) _ _ (by omega) b)),memory,Nat.add_sub_cancel]

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Sieve
