import Rule30.QueueVetoApertureClock

/-! Two finite starts on common periodic backgrounds. The western
controller repeats every 70 slots and the active clock persists on
both orbits regardless of all later readings. -/
namespace Rule30.QueueVeto.Aperture
open TagRelay TagRelay.Apex
open TrackChime
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open HiddenTile.Fir (view)
open Packet (Has agree evolve)
open Plan.Packed (join)
open Ruler (frame)
set_option maxRecDepth 6000
set_option maxHeartbeats 1800000
set_option Elab.async false
open Holly.Home.Sixteen (place placed repeating limit)
open Beacon.Long (test count)

def row (b : Bool) : Row := fun i =>
  if i<0 then Octet.control 136 i else if i<29 then (code 5).testBit i.toNat
  else (seed b).testBit (i-29).toNat

theorem starts (b : Bool) : At (row b) 136 2 := by
  unfold At
  rw [show Octet.encode (Octet.focus 136) (Octet.idle 136) 2=5 by decide]
  constructor
  · intro i l
    rw [row,if_pos l]
  intro i l
  change i<29 at l
  rw [row,if_neg (by omega),if_pos (by omega),Int.zero_add,show ((i:Int).toNat)=i by omega]

theorem prepared (b : Bool) : Prepared (row b) b := by
  intro i _
  rw [row,if_neg (by omega),if_neg (by omega),show (29+(i:Int)-29).toNat=i by omega]

theorem selected (b : Bool) : row b 115=b := by
  rw [row,if_neg (by decide),if_neg (by decide)]
  cases b <;> decide +kernel

theorem shared (i : Int) (h : i≠115) : row false i=row true i := by
  unfold row
  split
  · rfl
  split
  · rfl
  rename_i _ l
  simp only [seed,Nat.testBit_or,if_false,if_true, Bool.false_eq_true, Nat.zero_testBit,
    Nat.testBit_two_pow,decide_eq_false (show 86≠(i-29).toNat by omega)]

theorem east (b : Bool) (i : Int) (h : 115<i) : row b i=false := by
  rw [row,if_neg (by omega),if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  have p : seed b<2^87 := by cases b <;> decide +kernel
  exact Nat.lt_of_lt_of_le p (Nat.pow_le_pow_right (by decide) (by omega))

theorem west :
    ∃a p,0<p ∧ a+p≤limit 73400320 73400320 ∧ ∀b,Birch.Exterior (row b) a p := by
  let i := Octet.encode (Octet.focus 136) (Octet.idle 136) 2
  have z : At (place (Octet.control 136) i) 136 2 := placed _ _
  have e := (steps z 70).base
  rw [Octet.periodic 136] at e
  have v := repeating (y:=Octet.control 136) (i:=i) (t:=73400320) (d:=73400320)
    (by decide) (by decide) (by
      intro j l
      rw [view,Int.sub_self,Int.zero_add]
      exact e _ l)
  obtain ⟨a,p,u,h,g⟩ := v
  refine ⟨a,p,u,h,?_⟩
  intro b k
  unfold row
  rw [if_pos (by omega),if_pos (by omega)]
  exact g k

theorem ticking {x : Row} (a : At x 136 2) : Cycle.Active x 73400320 := by
  have f (n : Nat) : Octet.focus (136+70*n)=2 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,Octet.focus,Trio.repeatFocus]
      exact ih
  have d (n : Nat) : Octet.idle (136+70*n)=Octet.idle (70*n) := by
    unfold Octet.idle
    rw [show (136+70*n)/2%2=(70*n)/2%2 by omega]
  refine ⟨by decide,?_,?_⟩
  · intro i l
    have p := (steps a 70).base i l
    rw [Octet.periodic 136] at p
    exact p.trans (a.base i l).symm
  intro n
  have p := (steps a (70*n)).word
  have q := (steps a (70*(n+1))).word
  rw [f,d,←Nat.mul_assoc] at p
  rw [f,d,←Nat.mul_assoc,Octet.opposite,Nat.mul_succ] at q
  let s := stageAt x 136 2 (70*n)
  let t := stageAt x 136 2 (70*(n+1))
  let j := Octet.probe (Octet.idle (70*n)) s t
  obtain ⟨b,c,r,l⟩ := Octet.apart (Octet.idle (70*n)) s t
  change j<12 at r
  refine ⟨↑j,by omega,by omega,?_⟩
  have k := p j (Nat.lt_of_lt_of_le r b)
  have m := q j (Nat.lt_of_lt_of_le r c)
  rw [Int.zero_add] at k m
  exact fun e => l (k.trans (e.trans m.symm))

theorem pair (b dense : Bool) :
    Cycle.Active (row b) 73400320 ∧ Input (run (row b) 13722) b ∧
    Arrives (run (row b) 13732) b ∧
    ∀t,t<2097152 → (test count dense (row b) t ↔ b=true ∧ t=1065247) := by
  have v := starts b
  have z := loaded v
  rw [show Octet.encode (Octet.focus 136) (Octet.idle 136) 2=5 by decide] at z
  unfold Octet.tape Octet.slot at z
  exact ⟨ticking v,present z (prepared b),(trigger v (prepared b)).1,
    fun _ l => twoSlots v (prepared b) _ l⟩

end Rule30.QueueVeto.Aperture
