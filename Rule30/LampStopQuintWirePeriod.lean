import Rule30.LampStopQuintWireStream
import Rule30.PacketSpatial

/-!
An eventually periodic job stream implies an eventually periodic
spatial tail. Both initial bits have one common western tail and a
blank east. The bounds are existence bounds, not practical sizes.
-/
namespace Rule30.LampStop.Quint.Wire.Stream
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1400000

def Repeats (f : Feed) (n p : Nat) := 0<p ∧ ∀i,n≤i → f (i+p)=f i
def bound (k : Nat) := 14+730*k+2^(1044*k)

variable {f : Feed} {n p : Nat}

theorem Repeats.close (h : Repeats f n p) (b : Bool)
    (i : Int) (l : i≤ -14-730*↑(n+p:Nat)) :
    right (start f b) (522*(n+p)) i=right (start f b) (522*n) (i+↑(730*p:Nat)) := by
  have u := advance (begin f b) (n+p) (i+↑(522*(n+p):Nat)) (by omega)
  have w := advance (begin f b) n (i+↑(730*p:Nat)+↑(522*n:Nat)) (by omega)
  rw [prepared,face,if_pos (by omega),Nat.zero_add] at u w
  have e : ∀k,f (n+p+k)=f (n+k) := by
    intro k
    rw [show n+p+k=n+k+p by omega,h.2 _ (by omega)]
  have z := same e (0-208*↑(n+p:Nat)) (208*↑p) (i+↑(522*(n+p):Nat))
  rw [show (0:Int)-208*↑(n+p:Nat)+208*↑p=0-208*↑n by omega,
    show i+↑(522*(n+p):Nat)+208*↑p=i+↑(730*p:Nat)+↑(522*n:Nat) by omega] at z
  exact u.trans (z.trans w.symm)

theorem Repeats.common (h : Repeats f n p) :
    ∃a d : Nat,0<d ∧ a+d≤bound (n+p) ∧ ∀b : Bool,
      (∀i : Int,i≤ -↑a → start f b (i-↑d)=start f false i) ∧
      (∀i : Int,0<i → start f b i=false) := by
  have b := h.1
  have g := determines (d:=730*p) (by omega) (t:=522*(n+p)) (s:=522*n)
    (by omega) (h.close false)
  obtain ⟨a,d,m,u,w⟩ := g.repeats
  rw [show 2*(522*(n+p))=1044*(n+p) by omega] at u
  refine ⟨14+730*(n+p)+a,d,m,by unfold bound;omega,fun r => ⟨?_,?_⟩⟩
  · intro i l
    rw [←w i (by omega),start,start,prepared,prepared,face,face,
      if_pos (by omega),if_pos (by omega)]
  intro i l
  rw [start,prepared,face,if_neg (by omega),if_neg (by omega)]

theorem one_site (f : Feed) (b d : Bool) :
    put (start f b) (-4) d=start f d := by
  funext i
  rw [put,start,start,prepared,prepared,face,face]
  by_cases z : i<0-13
  · rw [if_neg (by omega),if_pos z,if_pos z]
  rw [if_neg z,if_neg z]
  by_cases l : i≤0
  · rw [if_pos l,if_pos l]
    have e : ∀b d, ∀n : Fin 14,
        (if n.val=9 then d else (initial (branch b)).bits.testBit n.val)=
          (initial (branch d)).bits.testBit n.val := by decide +kernel
    simp only [show (i= -4)=((i-(0-13)).toNat=9) by apply propext;omega]
    exact e b d ⟨(i-(0-13)).toNat,by omega⟩
  rw [if_neg (by omega),if_neg l,if_neg l]

end Rule30.LampStop.Quint.Wire.Stream
