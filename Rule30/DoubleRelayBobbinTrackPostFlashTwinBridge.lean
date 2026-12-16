import Rule30.DoubleRelayBobbinTrackPostFlashTwinMovie
import Rule30.PentaBridgeStrip

/-! Equal-time transmission of a real generated cyclic-tag singleton.
The western strip and all wake dates up to and including the first
are independent of the tape. Only the 29 source sites vary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin.Bridge
open Rotor.Front.Pair.Compass.Queue.Flare
open Penta
open Penta.Bridge (source raw rawBits q input program tape epoch dist calendar)
set_option Elab.async false

def row (b : Bool) := connect (source b) 7163 (-1638)
def panel (b : Bool) := Beam.east (row b) (-230953)

theorem geometry :
    mouth 7163=229315 ∧ shift 7163 (-1638)=230953 ∧ delay 7163=465778 := by
  decide +kernel

theorem independent (j : Int) (l : j<230926 ∨ 230954<j) :
    row false j=row true j := by
  by_cases r : j<mouth 7163-↑(7163:Nat)
  · exact common Penta.Bridge.strict r
  rw [row,row,connect,connect,if_neg r,if_neg r,geometry.2.1]
  rcases l with a|a
  · rw [Penta.Bridge.shared _ _ (by omega),Penta.Bridge.shared _ _ (by omega)]
  have g (b : Bool) : source b (j-230953)=false := by
    have h := Penta.Bridge.inputTop b (j-230926).toNat
    rw [show (-27:Int)+↑(j-230926).toNat=j-230953 by omega] at h
    rw [h]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (show rawBits b<2^29 by cases b <;> decide +kernel)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  rw [g,g]

theorem west (b : Bool) (j : Int) (l : j<13) : row b j=bit (38+j) :=
  exterior _ _ _ _ l

theorem region (b : Bool) (u : Nat) (j : Int) (l : -8801≤j-↑u) :
    run (row b) u (j+230953)=run (source b) u j := by
  rw [row,←geometry.2.1,ray _ _ _ _ _ (by omega)]

theorem stream (b : Bool) (u : Nat) (j : Int) (l : -27≤j-↑u) :
    run (row b) u (j+230953)=run (raw b) u j :=
  (region b u j (by omega)).trans (Penta.Bridge.keep b u j l)

theorem retained (b : Bool) : Veil.Past.Retains q (raw b) (panel b) 2 := by
  intro j l u
  have g : -27≤q.tap (Veil.rank j) := by
    have v : q.tap (Veil.rank 2)= -27 := Penta.Bridge.taps 2
    rcases Nat.eq_or_lt_of_le l with rfl|a
    · rw [v]; exact Int.le_refl _
    exact v ▸ Int.le_of_lt (q.decreasing (show Veil.rank j<Veil.rank 2 by
      unfold Veil.rank; omega))
  let z := q.tap (Veil.rank j)+↑(q.P*u)
  change run (panel b) (q.P*u) z=run (raw b) (q.P*u) z
  rw [panel,Beam.translate,Int.sub_neg]
  exact stream b _ _ (by unfold z; omega)

theorem replay (b : Bool) (i : Fin 3) :
    let t := Veil.opening program q (panel b) 2 i.val
    t=calendar b i.val ∧
    Veil.head q (panel b) t=(tape b i.val).head?.getD false :=
  ⟨(Veil.Past.openings (Penta.Bridge.loaded b) (Penta.Bridge.born b).1
    (retained b) (Nat.le_of_lt_succ i.isLt)).trans (Penta.Bridge.date b i),
    Veil.Past.liveRead (Penta.Bridge.loaded b) (Penta.Bridge.born b).1
    (retained b) (Nat.le_of_lt_succ i.isLt)⟩

theorem issue (b : Bool) :
    let t := Veil.opening program q (panel b) 2 b.toNat
    Veil.write program q (panel b) t=[b] ∧ tape b 2=[b] := by
  dsimp only
  let i : Fin 3 := ⟨b.toNat,by cases b <;> decide⟩
  have h := replay b i
  refine ⟨?_,(Penta.Bridge.born b).1⟩
  change Veil.write program q (panel b) (Veil.opening program q (panel b) 2 i.val)=[b]
  rw [Veil.write,h.2,h.1,Penta.Bridge.cursor]
  cases b <;> rfl

theorem heads (b : Bool) (i : Fin 3) :
    run (row b) (epoch b i.val) (Penta.Bridge.site b i.val+230953)=
      (tape b i.val).head?.getD false := by
  rw [stream]
  · exact Penta.Bridge.sample b i
  have : dist i.val≤27 := (show ∀j : Fin 3,dist j.val≤27 by decide) i
  unfold Penta.Bridge.site; omega

theorem generated (b : Bool) : run (row b) 2776 233702=b := by
  have h := stream b 2776 2749 (by decide)
  rw [show (2749:Int)+230953=233702 by decide,Penta.Bridge.same] at h
  exact h

theorem route (b : Bool) : Pin.Passage.Open (row b) 2776 233702 4387 := by
  intro u h
  rw [show (233702:Int)-↑u-1=2749-↑u-1+230953 by omega,region _ _ _ (by omega)]
  exact Penta.Bridge.gates b u h

theorem ordinary (b : Bool) : Record (run (row b)) 465778 b := by
  have h := original (source b) 7163 (-1638)
  rw [geometry.2.2,Penta.Bridge.result] at h
  exact h

theorem edited (b : Bool) : Record (changed (row b) 2776 233702) 465778 (!b) := by
  have h := reversed (held (source b) 7163 (-1638))
    (d:=2776) (k:=4387) (i:=233702) (by decide +kernel) (route b)
  rw [show 2776+4387=7163 by decide,geometry.2.2,incoming,Penta.Bridge.result] at h
  exact h

theorem causal (b : Bool) :
    run (row b) 2776 233702=b ∧
    Record (run (row b)) 465778 b ∧
    Record (changed (row b) 2776 233702) 465778 (!b) :=
  ⟨generated b,ordinary b,edited b⟩

/-- The unedited datum observed at any of these stationary copies is
the halt bit after accounting for polarity. -/
theorem verdict (b : Bool) (m : Nat) :
    run (row b) (465788+26*m) (Age.place m)=parity m ↔
      Halts CTS.next CTS.halted (Penta.Bridge.initial b) := by
  rw [show 465788+26*m=465778+26*m+10 by omega,(ordinary b).data,Penta.Bridge.halts]
  cases b <;> cases parity m <;> decide

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Twin.Bridge
