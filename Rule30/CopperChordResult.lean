import Rule30.CopperChordCycle

/-! One physical launch site supplies the first command and the stationary monitor.
Both flanks are fixed for all widths. The monitor branches on this shared input,
not on a later generated command. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false

theorem bothFlanks :
    ∃ l r : Nat, 0<r ∧ ∀ h b,
      (∀i : Int, i≤ (-1:Int)-(l:Int) → board h b (i-(r:Int))=board h b i) ∧
      (∀i≥(fixture h).base.bound+(fixture h).shift,board h b i=false) := by
  refine ⟨key.floor,key.gap,key.positive,fun h b =>
    ⟨?_,(fixture h).blank key b⟩⟩
  intro i a
  rw [board,Head.row,west _ _ _ _ (by omega),west _ _ _ _ (by omega)]
  let k := ((-1:Int)-(key.floor:Int)-i).toNat
  rw [show i-↑key.gap= -1-↑(key.floor+k+key.gap) by unfold k;omega,
    key.fixed,show -1-↑(key.floor+k)=i by unfold k;omega]

theorem shared (h : Nat) (b : Bool) :
    let d := fixture h
    let x := board h b
    let c := d.clock key b
    c.tap 1=2 ∧ x 2=b ∧ d.tape x=go h b ∧ Binary.Loaded c source ∧
    Binary.parse c (Fast.raw source).length x 0 (go h b)=true ∧
    (∀k, let y := frame x (d.visit b k)
         (∀j w,Binary.parse c (Fast.raw source).length y j w=true ↔
           k=j ∧ w=(iterateSource CTS.next (root h b) k).tape) ∧
         ∃t,0<t ∧ (∀i,Binary.Move c (Fast.shape source) y i ↔ i=t) ∧
           d.visit b k+c.P*t=d.visit b (k+1)) ∧
    ((∃t,report x t) ↔ ∃j,Track.Triple (root h b) j) ∧
    (∀t,report x t ↔ b=true ∧ ∃k,t=date key.polarity k) ∧
    Carillon.flip x=board h (!b) :=
  let d := fixture h
  ⟨d.tap key b,pin key b d.east,d.input key b,d.loaded key b,(d.contact key b).2.2,
    fun k => d.read key b k (live h b _),exact h b,reports h b,veto h b⟩

end Rule30.Copper.Chord
