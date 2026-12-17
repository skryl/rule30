import Rule30.TrackFlagPocketCore

/-! The four leading zeros of every received packet may be
omitted. A completed or skipped block always leaves the packet
register empty. -/
namespace Rule30.TrackPairRead.Pocket
open TrackFlag.Slate
open TrackFlag.Slate.Registers (Buffer image)
open Rotor.Front.Pair.Compass.Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2100000

variable {p : CTS.Program}

structure Partial where
  index : Fin 16
  value : Fin (2^(index.val-4))

def short (s : Pipe p) := s.value.val<2^(s.index.val-4)

theorem empty (s : State p) : short (ready s) := by
  exact Nat.two_pow_pos _

theorem receiving {f : Nat → Pipe p} {g : Nat → Bool} {n x i : Nat}
    (h : channel n x f g) (a : f 0=ready (f 0).core) (u : i<span n) :
    short (f i) := by
  let k := i/16
  let j := i%16
  unfold span at u
  have b : k<n*n := by unfold k;omega
  have l : j<16 := Nat.mod_lt _ (by decide)
  have m := bounded n x k
  have r := buffered (fun y => f (16*k+y)) (fun y => g (16*k+y)) m
    (aligned h a (by omega)) (by
      intro y d
      have t := h (16*k+y) (by unfold span;omega)
      rw [wire,show (16*k+y)/16=k by omega,show (16*k+y)%16=y by omega] at t
      simpa only [Nat.add_assoc] using t) l
  dsimp only at r
  rw [short,show i=16*k+j by unfold k j;omega,r.2.1,r.2.2.1]
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rw [←Nat.pow_add]
  exact Nat.lt_of_lt_of_le m (Nat.pow_le_pow_right (by decide : (2:Nat)>0)
    (by omega : 12≤j-4+(16-j)))

theorem compact (p : CTS.Program) (q : Nat) (w : Word) (e : Nat) :
    short (memory p q w e) := by
  by_cases d : enabled q e
  · obtain ⟨a,g,l,h⟩ := cover d
    have r := clear (q:=q) p w a (fun _ => g.2)
    have y : e-a<width a := by omega
    rw [show e=a+(e-a) by omega]
    by_cases b : ask a=Rotor.Front.Pair.Compass.Queue.body w
    · exact receiving (f:=fun j => memory p q w (a+j)) (i:=e-a) (live p g b) r y
    rw [silent p g b (Nat.le_of_lt y),r]
    exact empty _
  rw [clear p w e (fun h => False.elim (d h))]
  exact empty _

def part (r : Buffer p) : Partial :=
  ⟨r.index,⟨r.value.val%2^(r.index.val-4),Nat.mod_lt _ (Nat.two_pow_pos _)⟩⟩

def word (s : Partial) : Fin 65536 :=
  ⟨s.value.val,Nat.lt_of_lt_of_le s.value.isLt
    (Nat.pow_le_pow_right (by decide) (by omega : s.index.val-4≤16))⟩

theorem stored {r : Buffer p} (h : short (image r)) : word (part r)=r.value := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt h

structure Packet (p : CTS.Program) where
  pointer : Pointer p
  data : Partial

def unfoldPacket (r : Packet p) : Buffer p :=
  ⟨load r.pointer,r.data.index,word r.data⟩

def packPacket (r : Buffer p) : Packet p := ⟨keep r.core,part r⟩

theorem packed {r : Buffer p} (g : valid r.core) (h : short (image r)) :
    reduce (image (unfoldPacket (packPacket r)))=reduce (image r) := by
  simp only [reduce,image,unfoldPacket,packPacket,kept r.core g,stored h]
  rfl

end Rule30.TrackPairRead.Pocket
