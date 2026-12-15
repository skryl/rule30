import Rule30.WatchHeadCanalDualPhase

/-! A two-tick raw header 10101. Its first command consumes a
neutral bit without emitting anything, and its second command
conditionally writes the one used by the first generated mark. -/
namespace Rule30.Cable.Dual
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)

def origin : Clock := Rounds.clock 0 0x34 1 0 0 ((Rounds.initial 0 0x34).returns (k:=0) (by decide))

theorem loadedOrigin : origin.Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (walk 0x34 1).testBit (1+i.val))=Fast.raw program := by decide +kernel
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←((Rounds.initial 0 0x34).run 1) (1+i.val)]
  change frame (Rounds.install 0 0x34) 1 (Flare.site 0+↑(0:Nat)+1+↑i.val)=_
  congr 1;omega

def entry (n : Nat) (a b : Bool) := launch 0 (raw n a b)
def rank (n : Nat) := launch (address n) (payload n true)
def age (n : Nat) (a : Bool) := rank n-entry n a true
def epoch (n : Nat) := 2*age n false
def gap (n : Nat) := 2^(address n-3)
def bitAt (n i : Nat) := origin.row (rank n-16+2*i) (origin.tap (address n+1))
def skew (n : Nat) := search (good (bitAt n)) (24*gap n)
def ref (n : Nat) := Focus.age origin (2*skew n)
def negative (n : Nat) := bitAt n (skew n)
def Valid (n : Nat) (a b : Bool) := b=true ∨ a=negative n
def ray (n : Nat) := (ref n).tap (address n+1)

variable (n : Nat) (a b : Bool)

theorem loaded : (ref n).Loaded program := Focus.agedLoaded _ _ loadedOrigin

theorem period : (ref n).P=2 := rfl

theorem offset : entry n a b=entry n false false+2*a.toNat+16*b.toNat := by
  rw [entry,entry,formula,formula,raw,raw,body,body,body,body]
  simp only [Nat.pow_zero,Nat.one_mul,Bool.toNat_false]
  omega

theorem landing : entry n a true+age n a=rank n := by
  have z := (Focus.Path.reaches (p:=program) (path n a true).live).2
  rw [reached] at z
  have e : entry n a true + Focus.Path.elapsed program (raw n a true) (index n)=rank n := z
  exact Nat.add_sub_of_le (Nat.le.intro e)

theorem trueAge : age n a=Focus.Path.elapsed program (raw n a true) (index n) := by
  rw [Focus.Path.elapsed,reached];rfl

theorem separation : age n true+2=age n false := by
  have p := landing n true
  have q := landing n false
  rw [offset] at p q
  simp only [Bool.toNat_true,Bool.toNat_false] at p q
  omega

theorem live : 0<age n true := by
  rw [trueAge]
  have a := Focus.agedLoaded origin (entry n true true) loadedOrigin
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Focus.Path.earlier a
    (w:=raw n true true) rfl (path n true true).live (by unfold index;omega : 0<index n))

theorem margin : 4<epoch n := by
  have := live n
  rw [epoch,←separation];omega

theorem powered : 2*(8*gap n)=2^(address n+1) := by
  rw [gap,←Nat.mul_assoc,show 2*8=2^4 by decide,←Nat.pow_add,
    show 4+(address n-3)=address n+1 by unfold address index;omega]

theorem reverse (k : Nat) : bitAt n (k+8*gap n)=(!bitAt n k) := by
  rw [bitAt,bitAt,show rank n-16+2*(k+8*gap n)=rank n-16+2*k+2^(address n+1) by
    rw [Nat.mul_add,powered];omega]
  exact Bool.eq_not_of_ne (origin.front ..).1

theorem positions :
    bitAt n (skew n+8)=true ∧ bitAt n (skew n+9)=true ∧
    (bitAt n (skew n)=false ∨ bitAt n (skew n+1)=false) := by
  have z := choose (reverse n)
  change good (bitAt n) (skew n)=true at z
  rw [good,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at z
  exact ⟨z.1.1,z.1.2,Bool.and_eq_false_iff.mp z.2⟩

theorem contact : (ref n).row (rank n) (ray n)=true := by
  have f := landing n false
  rw [offset] at f
  simp only [Bool.toNat_true,Bool.toNat_false] at f
  rw [ray,ref,Focus.location,Focus.aged]
  have h := (positions n).1
  rwa [bitAt,show rank n-16+2*(skew n+8)=2*skew n+rank n by omega] at h

theorem value (v : Valid n a b) :
    (ref n).row (entry n a b+age n false) (ray n)=b := by
  have f := landing n false
  rw [offset] at f
  simp only [Bool.toNat_true,Bool.toNat_false] at f
  rw [ray,ref,Focus.location,Focus.aged,offset]
  cases b
  · have g : a=negative n := v.resolve_left Bool.false_ne_true
    rw [g]
    have z : bitAt n (skew n+(negative n).toNat)=false := by
      unfold negative
      have l := (positions n).2.2
      cases e : bitAt n (skew n)
      · exact e
      exact l.resolve_left (by simp [e])
    rw [bitAt] at z
    simp only [Bool.toNat_false]
    rw [show 2*skew n+(entry n false false+2*(negative n).toNat+16*0+age n false)=
      rank n-16+2*(skew n+(negative n).toNat) by omega]
    exact z
  cases a
  · have z := (positions n).1
    rw [bitAt] at z
    simp only [Bool.toNat_true,Bool.toNat_false]
    rw [show 2*skew n+(entry n false false+2*0+16*1+age n false)=
      rank n-16+2*(skew n+8) by omega]
    exact z
  have z := (positions n).2.1
  rw [bitAt] at z
  simp only [Bool.toNat_true]
  rw [show 2*skew n+(entry n false false+2*1+16*1+age n false)=
    rank n-16+2*(skew n+9) by omega]
  exact z

end Rule30.Cable.Dual
