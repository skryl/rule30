import Rule30.TagRelayApexBusyGate
import Rule30.TagRelayApexSirenPhysical

/-! The first missed and all accepted 0110 packets correspond to
actual flag heads on the same growing Siren tape. Every later report
requires a prior genuine attempt. -/
namespace Rule30.TagRelay.Apex.Busy
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Siren (flag after)
open Rule30.Packet (Has)
set_option maxHeartbeats 5000000

/-- Forget only the distinction between the first and later flags.
Unreachable labels may map to the empty state. -/
def refer (i : Nibble) : Nibble := [
  8,15,3,8,8,5,8,12,6,5,8,13,8,8,8,4][i.val]!

def input (i : Nibble) := Siren.Source.input (refer i)
def current (i : Nibble) (n : Nat) := Siren.Source.current (refer i) n
def requested (i : Nibble) (n : Nat) := (current i n).tape.take 4=flag
def choose (w : Word) := (seeds.find? (fun i => input i == w)).getD empty

variable {i : Nibble} {x : Row}

theorem selected (h : i∈seeds) : refer i∈Siren.Source.seeds := by decide +revert +kernel
theorem listed (h : i∈seeds) : i∈labels := by decide +revert +kernel

theorem translated (h : i∈seeds) (n : Nat) :
    refer (position i n)=Siren.position (refer i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [next,Siren.next,←ih]
    exact (show ∀v : Nibble,v∈labels → refer (move v)=Siren.move (refer v)
      by decide +kernel) _ (stays i (listed h) n)

theorem encoding : ∃e : Encoding,∀i : Nibble,i∈seeds → Prepared (e.row (input i)) i := by
  obtain ⟨e,h⟩ := (repeats 1).encoding (by decide) choose
  refine ⟨e,fun i a => ?_⟩
  have g := h (input i)
  have b : ∀j : Nibble,j∈seeds → choose (input j)=j := by decide +kernel
  rwa [b _ a] at g

theorem mark (h : i∈seeds) (n : Nat) :
    requested i n ↔ position i n=closed ∨ position i n=5 := by
  rw [requested,current,Siren.flag_iff (selected h),←translated h]
  exact (show ∀v : Nibble,v∈labels → (refer v=5 ↔ v=closed ∨ v=5) by
    decide +kernel) _ (stays i (listed h) n)

theorem attempt (g : Prepared x i) (h : i∈seeds) (n : Nat) :
    Has (run x (visit*n+1683)) (-784) 4
      (if (current i n).tape.take 4=flag then 6 else if position i n=ordinary then 1 else 0) ∧
    run x (visit*n+1683) (-785)=decide (position i n≠5) := by
  have e := sent g (listed h) n
  by_cases b : (current i n).tape.take 4=flag
  · rw [if_pos b]
    rw [data,if_pos ((mark h n).mp b)] at e
    exact e
  rw [if_neg b]
  rw [data,if_neg (mt (mark h n).mpr b)] at e
  exact e

theorem rearmed (h : i∈seeds) (n : Nat) :
    position i (n+1)=5 ↔ requested i n := by
  rw [next,mark h]
  exact (show ∀v : Nibble,v∈labels → (move v=5 ↔ v=closed ∨ v=5) by
    decide +kernel) _ (stays i (listed h) n)

theorem second (g : Prepared x i) (h : i∈seeds) (n : Nat) :
    Has (run x (visit*(n+1)+2066)) (-877) 4
      (if (current i n).tape.take 4=flag then 6 else 0) := by
  rw [run_add]
  have a := Siren.packet (f:=step) (k:=spins) (launch (ready g (n+1)))
  by_cases b : (current i n).tape.take 4=flag
  · rw [if_pos b]
    rw [if_pos ((rearmed h n).mpr b)] at a
    exact a
  rw [if_neg b]
  rw [if_neg (mt (rearmed h n).mp b)] at a
  exact a

theorem detected (g : Prepared x i) (h : i∈seeds) (dense : Bool) (t : Nat) :
    Beacon.found false dense x t ↔ ∃n,t=visit*(n+1)+2109 ∧ requested i n := by
  rw [alarm g]
  constructor
  · rintro ⟨_|n,rfl,b⟩
    · have q : ∀j : Nibble,j∈seeds → j≠5 := by decide +kernel
      exact False.elim (q _ h b)
    exact ⟨n,rfl,(rearmed h n).mp b⟩
  rintro ⟨n,rfl,b⟩
  exact ⟨n+1,rfl,(rearmed h n).mpr b⟩

theorem detects (g : Prepared x i) (h : i∈seeds) (dense : Bool) :
    (∃t,Beacon.found false dense x t) ↔ Siren.Source.halts (refer i) := by
  rw [Siren.Source.halt_iff (selected h)]
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨n,_,p⟩ := (detected g h dense t).mp a
    have b := (Siren.flag_iff (selected h) n).mp p
    apply Classical.byContradiction
    intro r
    have e := (show ∀j : Nibble,j∈seeds → refer j≠Siren.start →
      refer j∈[Siren.ordinary,Siren.pause,Siren.zero,Siren.empty] by decide +kernel) _ h r
    exact Siren.quiet _ e n b
  intro r
  have e := (show ∀j : Nibble,j∈seeds → refer j=Siren.start → j=Busy.start by
    decide +kernel) _ h r
  subst i
  exact ⟨_,(sends g dense _).mpr ⟨4,rfl,by decide⟩⟩

theorem unedited (g : Prepared x Busy.start) (dense : Bool) :
    Has (run x 53565) (-784) 4 6 ∧ run x 53565 (-785)=true ∧
    Has (run x 53948) (-877) 4 0 ∧
    (∀t<71285,¬Beacon.found false dense x t) ∧
    ∀n,Has (run x (visit*(4+n)+1683)) (-784) 4 6 ∧
      run x (visit*(4+n)+1683) (-785)=false ∧
      Has (run x (visit*(4+n)+2066)) (-877) 4 6 ∧
      Beacon.found false dense x (visit*(4+n)+2109) := by
  have a := sent g (by decide) 3
  have d := Siren.packet (f:=step) (k:=spins) (launch (ready g 3))
  rw [missed] at a d
  rw [←run_add] at d
  refine ⟨a.1,a.2,d,?_,?_⟩
  · intro t l r
    obtain ⟨n,b,e⟩ := (sends g dense t).mp r
    unfold visit at b
    omega
  intro n
  have e := sent g (by decide) (4+n)
  have b := Siren.packet (f:=step) (k:=spins) (launch (ready g (4+n)))
  rw [train] at e b
  rw [←run_add] at b
  exact ⟨e.1,e.2,b,(sends g dense _).mpr ⟨4+n,rfl,by omega⟩⟩

end Rule30.TagRelay.Apex.Busy
