import Rule30.QueueVetoCarryBoot

/-! All ranks use one clock on the entire physical installation.
The original opening date can change, while the chosen residue,
retry and measured bit are exactly preserved. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Veil (rank readAt cursor width origin period)
open Penta.Veil.Boot (seed seek)
variable (p : CTS.Program) (q : Panel) (w : Word) (k r : Nat)
variable (h : 2∣q.P) (l : w.length≤k+1)
local notation "S" => seed q w
local notation "C" => device p q w (seed q w) k r h

theorem based (j : Nat) (a : j≤k) :
    Reader.mask C w.length j=Penta.Veil.mask q w.length S j := by
  rw [Reader.mask,unchanged p q w S k r h _ _ (by unfold rank;omega)]
  rfl

include l

theorem loads : Reader.Loaded C w := by
  intro i b
  rw [based p q w k r h i (by omega)]
  exact Penta.Veil.Boot.calibrated q w i b

theorem flags : Reader.Flags C w.length := by
  intro i a
  rw [Reader.request,Penta.Veil.Boot.offset,Penta.Veil.Boot.size_start,Nat.add_sub_cancel,
    unchanged p q w S k r h _ _ (by unfold rank Penta.Veil.Boot.ray;omega),←q.clock]
  exact Penta.Veil.Boot.signal q w i a

theorem onward (n : Nat) (live : line p w n≠[]) :
    let u := Reader.walk p C (w.length+n)
    u%8≠0 ∧ cursor u=n ∧ width u=n+(line p w n).length ∧
      origin u=w.length ∧ Reader.head C u=(line p w n).head?.getD false :=
  Reader.command p C w (loads p q w k r h l) (flags p q w k r h l) n live

theorem headCell (n : Nat) (live : line p w n≠[]) :
    let u := Reader.walk p C (w.length+n)
    let t := 1+q.P*readAt u
    run (Rekey.station p q w k r) t ((C).tap (rank n)+Rekey.offset p q w S k r+↑t)=
      (line p w n).head?.getD false := by
  obtain ⟨_,a,_,_,b⟩ := onward p q w k r h l n live
  rw [Reader.head,a,raw] at b
  exact b

variable (live : line p w k≠[])
include live

theorem phase :
    readAt (Reader.walk p C (w.length+k))%period k=Rekey.residue p q w S k := by
  have past := Penta.Veil.earlier_live p w k live
  have a := loads p q w k r h l
  have b := flags p q w k r h l
  have f := Penta.Veil.Boot.known q w
  have t := (Reader.layout p C w a k past).1
  have u := (Penta.Veil.layout p q w f k past).1
  obtain ⟨d,v,e⟩ := List.exists_cons_of_ne_nil live
  rw [Rekey.residue,(Reader.runs p C w a b k live).1,readAt,readAt,t,u,
    (Reader.schedule p C w a k past).2,(Penta.Veil.certified p q w f k past).2,e]
  obtain ⟨i,j,g⟩ := Rekey.cross w.length k _ _ d v (based p q w k r h k (Nat.le_refl _))
  rw [←Nat.add_mul_mod_self_left _ (period k) i,Nat.add_right_comm,g,
    Nat.add_right_comm,Nat.add_mul_mod_self_left]

theorem selected :
    q.P*Rekey.choose p k r (readAt (Reader.walk p C (w.length+k))%period k)+1=
      Rekey.whenRaw p q w S k r := by
  rw [phase p q w k r h l live];rfl

theorem later :
    readAt (Reader.walk p C (w.length+k))<Rekey.pick p q w S k r := by
  have b := Reader.runs p C w (loads p q w k r h l) (flags p q w k r h l) k live
  have g := Reader.layout p C w (loads p q w k r h l) k (Penta.Veil.earlier_live p w k live)
  have e := Penta.Chorus.extent p w k
  have a : 8^(width (Reader.opening p C w.length k))≤Rekey.span p k := by
    apply Nat.pow_le_pow_right (by decide)
    rw [g.2.1]
    omega
  have z : 8^k≤Rekey.span p k := Nat.pow_le_pow_right (by decide) (by omega)
  have f := g.2.2.2
  have d : 2*Rekey.span p k≤Rekey.pick p q w S k r :=
    (Rekey.limits p k r (Rekey.residue p q w S k) (Nat.mod_lt _ (Penta.Veil.large k))).1
  rw [b.1,readAt,g.1]
  omega

theorem voltage :
    run (Rekey.station p q w k r) (Rekey.whenRaw p q w S k r) (Rekey.boundary p q w S k r)=
      Reader.head C (Reader.walk p C (w.length+k)) := by
  rw [(onward p q w k r h l k live).2.2.2.2]
  apply Bool.eq_iff_iff.mpr
  have b := Rekey.fired p q w S k r h (Penta.Veil.Boot.known q w) live
  rw [Rekey.station,b]
  cases (line p w k).head? with
  | none => decide
  | some z => cases z <;> decide

end Rule30.QueueVeto.Carry
