import Rule30.SuccinctWestPacketRun

/-! A 20-ray block over the seven-cell product gate. The table
stores one window every 2,144 ticks. Only the two input pins
and one duplicate vary at launch. All windows are checked by
running the local rule in the kernel. -/
namespace Rule30.Succinct.West.Wave.Dock
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8192

def sheet : Nat → Nat
  | 0 => word Packet.supply 0 67
  | k+1 => join 1 (67*2^k) (sheet k) (sheet k)

theorem sheetBit (k i : Nat) (e : i<67*2^k) :
    (sheet k).testBit i=Packet.supply ↑i := by
  induction k generalizing i with
  | zero =>
    rw [sheet,takeWord _ _ _ _ e,Int.zero_add]
  | succ k ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc] at e
    by_cases h : i<67*2^k
    · have w := join_left (L:=1) (j:=0) (x:=sheet k) (y:=sheet k) (by decide) h
      simp only [bit,Nat.one_mul,Nat.add_zero] at w
      rw [sheet,w,ih _ h]
    have w := join_right (L:=1) (j:=0) (x:=sheet k) (y:=sheet k)
      (n:=67*2^k) (i:=i) (by omega)
    simp only [bit,Nat.one_mul,Nat.add_zero] at w
    rw [sheet,w,ih _ (by omega)]
    unfold Packet.supply pattern
    change Barrier.blue.testBit ((((3:Int)+↑(i-67*2^k:Nat))%67).toNat) =
      Barrier.blue.testBit ((((3:Int)+↑i)%67).toNat)
    congr 2
    omega

def pulse (a : Nat) := join 1 20 a (sheet 6)
def seed (u v : Bool) := 1940+294912*u.toNat+65536*v.toNat

def code : Bool → Bool → Nat → Nat
  | false,false,k => (0x79e007960079d007950079f007970079c00794 >>> (20*(k%8))) % 1048576
  | false,true,k => (0x1048e1071b1040a107b0104be10731104261079e104851071410407107b8104b5107381042b107951048f1071a1040b107b1104bf10730104271079f104841071510406107b9104b4107391042a10794 >>> (20*(k%32))) % 1048576
  | true,false,k => (0x48609487a54863c487924860e487a24863a487974860b487a64863e487904860d487a04863948794 >>> (20*(k%16))) % 1048576
  | true,true,k => (0x5879b587905879f58794 >>> (20*(k%4))) % 1048576

theorem initial : ∀u v,code u v 0=seed u v ∧ code u v 32=seed u v := by
  decide +kernel

theorem pins : ∀u v,∀i : Fin 20,
    (seed u v).testBit i.val =
    (if i.val=15 ∨ i.val=18 then u else if i.val=16 then v else (1940:Nat).testBit i.val) := by
  decide +kernel

theorem seven : ∀u v,∀i : Fin 7,
    (seed u v).testBit (13+i.val)=(Packet.data u v false false false).testBit i.val := by
  decide +kernel

def advance (a : Nat) := evolve (pulse a) 2144 % 1048576

theorem steps : ∀u v,∀i : Fin 32,
    advance (code u v i.val)=code u v (i.val+1) := by
  decide +kernel

end Rule30.Succinct.West.Wave.Dock
