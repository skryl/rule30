import Rule30.DoubleRelayBobbinTrackSwitchbackSkipPilot

/-! The singleton that was written and re-read under Veil now
controls a live route. A single toggle at the generated head
switches both the next physical appointment and its raw pin. -/
namespace Rule30.TrackChime.Switchback.Fork.Skip.Pilot
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}
open Rotor.Front.Pair.Compass
open Queue.Flare
open Quick.Seven.Library.Steer.Back (repair restore)
open DoubleRelay.Bobbin.Track (Quiet.Dock.west Quiet.Dock.solve Quiet.Beam.veto)
open Penta.Bridge (source rawBits raw q program)
variable {w : Waits}
open Penta
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Penta.Bridge (loaded born active calendar cursor taps date input)

theorem retained (w : Waits) (b : Bool) : Veil.Past.Retains q (raw b) (board w b) 2 := by
  intro j l u
  have g : -27≤q.tap (Veil.rank j) := by
    have v : q.tap (Veil.rank 2)= -27 := taps 2
    rcases Nat.eq_or_lt_of_le l with rfl|a
    · rw [v];exact Int.le_refl _
    exact v ▸ Int.le_of_lt (q.decreasing (show Veil.rank j<Veil.rank 2 by
      unfold Veil.rank;omega))
  let z := q.tap (Veil.rank j)+↑(q.P*u)
  change run (board w b) (q.P*u) z=run (raw b) (q.P*u) z
  exact stream w b _ _ (by unfold z;omega)

theorem replay (w : Waits) (b : Bool) (i : Fin 3) :
    let t := Veil.opening Penta.Bridge.program q (board w b) 2 i.val
    t=calendar b i.val ∧
    Veil.head q (board w b) t=(Penta.Bridge.tape b i.val).head?.getD false :=
  ⟨(Veil.Past.openings (Penta.Bridge.loaded b) (born b).1 (retained w b) (Nat.le_of_lt_succ i.isLt)).trans
    (Penta.Bridge.date b i),Veil.Past.liveRead (Penta.Bridge.loaded b) (born b).1 (retained w b)
    (Nat.le_of_lt_succ i.isLt)⟩

theorem issue (w : Waits) (b : Bool) :
    let t := Veil.opening Penta.Bridge.program q (board w b) 2 b.toNat
    Veil.write Penta.Bridge.program q (board w b) t=[b] ∧ Veil.origin t=2 ∧ Veil.width t=2 := by
  dsimp only
  let i : Fin 3 := ⟨b.toNat,by cases b <;> decide⟩
  have h := replay w b i
  change Veil.write Penta.Bridge.program q (board w b) (Veil.opening Penta.Bridge.program q (board w b) 2 i.val)=[b] ∧ _
  rw [Veil.write,h.2,h.1,cursor]
  constructor
  · cases b <;> rfl
  rw [←Penta.Bridge.date]
  have v := Veil.layout Penta.Bridge.program q (Penta.Bridge.input b) (Penta.Bridge.loaded b) i.val
    (Veil.earlier_live Penta.Bridge.program _ _ (Penta.Bridge.active b i))
  exact ⟨v.2.2.1,v.2.1.trans (by cases b <;> rfl)⟩


def toggled (w : Waits) (b : Bool) :=
  view (run (veto (board w b) 2776 2749) 4387) (-1862)

theorem gates (w : Waits) (b : Bool) :
    Pin.Passage.Open (board w b) 2776 2749 4387 := by
  intro u l
  rw [region _ _ _ _ (by omega),Penta.Bridge.gates b u l]

theorem cover (w : Waits) (b : Bool) (j : Int) (l : j<site true) :
    toggled w b j=receiver w b j := by
  rw [toggled,receiver,view,view,←Pin.Passage.splice,←run_add]
  rw [show site true=224 by rfl] at l
  exact Pin.Passage.west (by omega)

theorem switched (w : Waits) (b : Bool) :
    Open w 0 (toggled w b) true ∧ toggled w b (site true)=(!b) := by
  refine ⟨fresh (ready w b) (cover w b),?_⟩
  have h := Pin.Passage.carries (gates w b) (Nat.le_refl 4387)
  rw [toggled,view,←Pin.Passage.splice,←run_add,
    show (-1862:Int)+site true=2749-↑(4387:Nat) by decide,h]
  rw [show (2776:Nat)+4387=7163 by decide,
    show (2749:Int)-↑(4387:Nat)= -1638 by decide,region _ _ _ _ (by decide),Penta.Bridge.result]

/-- Exactly one report before the next admission. Both the live next
pin and the actual subsequent answer are read on the same orbit. -/
def Sends (w : Waits) (x : Row) (v : Bool) :=
  let t := announced w 0 true v
  let u := interval w 0 true v
  Open w 0 x true ∧ x (site true)=v ∧
    Open w (advance 0 v) (run x u) v ∧
    ∀d,(∀k r,k<u → (Heard d x k r ↔ k=t ∧ r=v)) ∧
      ∃q,NextPair d x t q (run x u (site v))

theorem sends (a : Open w 0 x true) : Sends w x (x (site true)) := by
  refine ⟨a,rfl,again a,?_⟩
  intro d
  refine ⟨fun _ _ l=>heard a d l _,?_⟩
  have p := aligned w x ⟨0,0,true⟩
  simp only [report,move,answer,Nat.zero_add,run] at p
  have r := (heard a d p.2.2 _).mpr ⟨rfl,rfl⟩
  have e := (echo a r).2
  rw [sampleAt,p.2.1] at e
  exact e

theorem causal (w : Waits) (b : Bool) :
    Sends w (receiver w b) b ∧ Sends w (toggled w b) (!b) ∧
    interval w 0 true false=interval w 0 true true+(147220+66441*w 1) := by
  have p := sends (ready w b)
  have q := sends (switched w b).1
  rw [pin] at p
  rw [(switched w b).2] at q
  exact ⟨p,q,separation ..⟩

theorem alarm (w : Waits) (b d : Bool) :
    (∃t,t<interval w 0 true b ∧ Heard d (receiver w b) t false) ↔
      Halts CTS.next CTS.halted (Penta.Bridge.initial b) := by
  rw [Penta.Bridge.halts]
  have a := ((causal w b).1.2.2.2 d).1
  constructor
  · rintro ⟨t,h,g⟩
    exact ((a t false h).mp g).2.symm
  intro g
  have p : announced w 0 true b < interval w 0 true b := by
    unfold interval announced;have := margin b;omega
  exact ⟨_,p,(a _ _ p).mpr ⟨rfl,g.symm⟩⟩

end Rule30.TrackChime.Switchback.Fork.Skip.Pilot
