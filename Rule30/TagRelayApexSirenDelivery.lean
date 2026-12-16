import Rule30.TagRelayApexSirenRetry
import Rule30.TagRelayApexSirenRead
import Rule30.TagRelayApexLossReceiver

/-! The four real source pops and the return message remain synchronized even
when any subset of previously emitted packets was damaged in transit. -/
namespace Rule30.TagRelay.Apex.Siren.Drop
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Rotor.Front.Pair.Compass.Siren (flag)
open Rule30.Packet (Has)
open Fir (view)

variable {x : Row} {i : Nibble}

def landing (x : Row) (e : Faults) (n : Nat) :=
  reading (trial x e (visit*n+16992))

theorem recovered (g : Prepared x i) (e : Faults) (n : Nat) :
    landing x e n=sample x n := by
  rw [landing,samples g n,show 16992=2066+14926 by decide,after x e n (by decide)]
  have a := launch (boundary g e n)
  by_cases p : position i n=5 ∧ e n=true
  · rw [p.1] at a
    rw [p.1,p.2]
    have u := (Loss.message_at (y:=Land.supply (carry spins (Stream.tape program 0)))
      a (far spins)).2
    rw [show 1456+10*distance spins=14926 by decide,
      show (distance spins:Int)-1182=165 by decide] at u
    funext j
    rw [reading,expected]
    split
    · have b := u _ ‹j<38›
      rw [view,Int.zero_add] at b
      exact b.symm
    rfl
  have b : clear (e n) (run (origin x e n) 2066)=run (origin x e n) 2066 := by
    cases q : e n
    · rfl
    exact Loss.unchanged (r:=reader) (y:=step.west (carry spins (Stream.tape program 0)))
      a (far spins) (fun h => p ⟨h,q⟩)
  rw [b,←run_add]
  exact values a

/-- On the faulty trajectory the landing still carries the head consumed
by the compiler and the appendant to the actual remaining queue. -/
theorem transition (g : Prepared x i) (h : i∈Source.seeds) (e : Faults) (n : Nat) :
    head (landing x e n)=(Source.current i n).tape.take 4 ∧
    (Source.current i (n+1)).tape=(Source.current i n).tape.drop 4 ++
      appendant (landing x e n) := by
  rw [recovered g e n]
  have d := read g h n
  exact ⟨d.1,d.2.1⟩

theorem delivery (g : Prepared x i) (h : i∈Source.seeds) (e : Faults)
    (dense : Bool) (t : Nat) :
    test dense (trial x e) t ↔
      ∃n,t=visit*n+2109 ∧ (Source.current i n).tape.take 4=flag ∧ e n=false := by
  rw [detected g]
  simp only [flag_iff h]

/-- One encoding for all four source inputs, with the fault schedule
quantified after the encoding. No detector state is fed into the return. -/
theorem complete :
    ∃a : Encoding, ∀i : Nibble,i∈Source.seeds →
      let x := a.row (Source.input i)
      ∀e : Faults,
        (∀n, Has (generated x e n) (-877) 4
          (if (Source.current i n).tape.take 4=flag then 6 else 0) ∧
          (∀j,trial x e (visit*n+2066) j≠generated x e n j ↔
            j= -876 ∧ e n=true ∧ (Source.current i n).tape.take 4=flag) ∧
          head (landing x e n)=(Source.current i n).tape.take 4 ∧
          (Source.current i (n+1)).tape=(Source.current i n).tape.drop 4 ++
            appendant (landing x e n)) ∧
        (∀dense t,test dense (trial x e) t ↔
          ∃n,t=visit*n+2109 ∧ (Source.current i n).tape.take 4=flag ∧ e n=false) := by
  obtain ⟨a,k⟩ := encoding
  refine ⟨a,fun i h e => ⟨fun n => ?_, delivery (k i h) h e⟩⟩
  simp only [flag_iff h]
  exact ⟨emission (k i h) e n,single (k i h) e n,transition (k i h) h e n⟩

end Rule30.TagRelay.Apex.Siren.Drop
