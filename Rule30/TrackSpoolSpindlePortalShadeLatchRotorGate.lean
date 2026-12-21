import Rule30.TrackSpoolSpindlePortalShadeLatchRotorScript
import Rule30.BobbinRelayRailTwinStageFiveBreak

/-!
Fifteen small readouts for the eight-state frame. They can test
subsets that meet each parity class. A final two-ray extension
selects the polarity while leaving every prepared continuation
intact. These readouts consume the frame.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade.Latch.Rotor.Decision
variable {x s : Tape} {n : Nat} {q : Index} {b : Bool}
open Five.Break (Gate)

structure Part where
  mask : Nat
  span : Nat
  bits : Nat
  past : Trace

def part (i : Fin 15) : Part :=
  match i.val with
  | 0 => ⟨153,10,0x32b,digits "21200212212"⟩
  | 1 => ⟨100,13,0xe2a,digits "2121221210221"⟩
  | 2 => ⟨103,13,0x92a,digits "2120022100021"⟩
  | 3 => ⟨139,16,0xaaa6,digits "212121212121212"⟩
  | 4 => ⟨129,16,0xa39a,digits "212121212102212"⟩
  | 5 => ⟨35,13,0x533,digits "2121221202020"⟩
  | 6 => ⟨118,16,0x8fb0,digits "221020200212122"⟩
  | 7 => ⟨17,10,0x2aa,digits "21212121212"⟩
  | 8 => ⟨136,10,0x8b,digits "21212221020"⟩
  | 9 => ⟨254,13,0x17b0,digits "0202020221212"⟩
  | 10 => ⟨32,13,0x1dd6,digits "2121212122102"⟩
  | 11 => ⟨69,13,0x18f2,digits "2121212121212"⟩
  | 12 => ⟨84,16,0x6ac6,digits "221022102210221"⟩
  | 13 => ⟨0,10,0x9b,digits "20202020020"⟩
  | _ => ⟨85,10,0x255,digits "02210221022"⟩

def Part.bit (p : Part) (q : Index) := p.mask.testBit q.val
def Part.gate (p : Part) (q : Index) : Gate :=
  ⟨word q,9,p.span,p.bits,1,(p.bit q).toNat,p.past⟩
def Part.load (p : Part) := (p.gate 0).load

set_option maxHeartbeats 28000000 in
theorem tested (i : Fin 15) (q : Index) : ((part i).gate q).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem send (i : Fin 15) (l : 2≤n) (d : drop x n=join q ((part i).load s)) :
    steps x (part i).past.length (n+8+(part i).span)=(part i).bit q ∧
    drop (steps x (part i).past.length) (n+9+(part i).span)=s := by
  obtain ⟨h,r⟩ := Stage.unpack d
  obtain ⟨a,u⟩ := Five.Break.Gate.run (s:=s) (tested i q) l h r
  have e := a 0 (by change 0<1;decide)
  change steps x (part i).past.length (n+(9+(part i).span-1)+0)=
    ((part i).bit q).toNat.testBit 0 at e
  change drop (steps x (part i).past.length) (n+(9+(part i).span))=s at u
  have yes (v : Bool) : v.toNat.testBit 0=v := by cases v <;> rfl
  rw [yes,show n+(9+(part i).span-1)+0=n+8+(part i).span by omega] at e
  exact ⟨e,by rwa [Nat.add_assoc]⟩

def polarity (b a : Bool) : Gate :=
  ⟨a.toNat,1,2,2*b.toNat,1,(a ^^ b).toNat,[if b then hot else cold]⟩

theorem polarityTest (b a : Bool) : (polarity b a).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

theorem output (l : 2≤n) (d : drop x (n+1)=(polarity b false).load s) :
    steps x 1 (n+2)=(x n ^^ b) ∧ drop (steps x 1) (n+3)=s := by
  have w : Window x n 1 (x n).toNat.testBit := by
    intro i hi
    rw [show i=0 by omega,Nat.add_zero]
    cases x n <;> rfl
  obtain ⟨h,u⟩ := Five.Break.Gate.run (s:=s) (polarityTest b (x n)) l w d
  have e := h 0 (by change 0<1;decide)
  change steps x 1 (n+2)=(x n ^^ b).toNat.testBit 0 at e
  have yes (v : Bool) : v.toNat.testBit 0=v := by cases v <;> rfl
  exact ⟨e.trans (yes _),u⟩

end Shade.Latch.Rotor.Decision
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
