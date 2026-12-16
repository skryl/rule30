import Rule30.CopperAltoResult
import Rule30.DoubleRelayBobbinTrackPostSeamPeriod

/-! A finite control block and an allowed meter word suffice to recover the whole western supply from the next western row. The eastern continuation is unrestricted. -/
namespace Rule30.Copper.Brass
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
open HiddenTile.Birch (Exterior)
open Alto hiding step
open Track.Post
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

def tile (x : Row) (p : Bool) : Prop :=
  (∃s : Meter.Slot,Packet.Has x 0 (HiddenTile.Holly.width (Meter.phase s))
    (HiddenTile.Holly.data (Meter.phase s))) ∧
  ∀i : Int,-524288≤i → i<0 → x i=load p (fun _ => false) i

def traceOK (x : Row) (u : Nat → Bool) := ∀n,tile (frame x n) (u n)

theorem occurs (g : Alto.ready x u m) : tile x (u 0) := by
  refine ⟨⟨m,g.word⟩,?_⟩
  intro i l r
  rw [g.base.trans (Alto.fixed u) i r]
  apply load_same _ r
  intro j h e
  omega

theorem presents (g : Alto.ready x u m) : traceOK x u := by
  intro n
  obtain ⟨_,a⟩ := returns g n
  exact occurs a

private theorem recover {t : Nat} (a : ∀j≥-(↑t:Int),x j=y j) (b : LeftEq (run x t) (run y t)) :
    x=y := by
  have z (k : Nat) (i : Int) (l : -↑t-↑k≤i) : x i=y i := by
    induction k generalizing i with
    | zero => exact a _ (by omega)
    | succ k ih =>
      by_cases s : -↑t-↑k≤i
      · exact ih i s
      have w := Routing.Op.edge x y t (i+t) (fun j hj => ih j (by omega))
      rw [b _ (by omega),Int.add_sub_cancel,Bool.xor_self] at w
      exact (by decide : ∀a b : Bool,false=(a ^^ b) → a=b) _ _ w
  exact funext fun i => z (-i).toNat _ (by omega)

theorem next {p : Bool} (g : tile x p) : LeftEq x (load p (run x 524288)) := by
  obtain ⟨⟨s,h⟩,v⟩ := g
  let y := run x 524288
  let z : Row := fun j => if j<0 then Meter.block y j else x j
  have f : Held z (Meter.block y) (Meter.phase s) := by
    refine ⟨fun i hi => if_pos hi,?_⟩
    intro i l
    rw [show z (0+↑i)=x (0+↑i) from if_neg (by omega)]
    exact h _ l
  have e := Meter.blockHeld (y:=y) (m:=s) f p
  have low : LeftEq (Meter.setPin z p) (load p y) := by
    intro i hi
    rw [load,Meter.setPin,Meter.setPin,show z i=Meter.block y i from if_pos hi]
  have a : ∀j≥(-524288:Int),x j=Meter.setPin z p j := by
    intro j hj
    by_cases l : j<0
    · rw [low _ l,v _ hj l]
      apply load_same _ l
      intro k r q
      omega
    rw [Meter.setPin,if_neg (by omega),show z j=x j from if_neg l]
  exact (show LeftEq x (Meter.setPin z p) from fun i _ =>
    congrFun (recover (t:=524288) a e.base.symm) i).trans low

end Rule30.Copper.Brass
