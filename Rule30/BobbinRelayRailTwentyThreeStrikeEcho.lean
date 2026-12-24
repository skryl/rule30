import Rule30.BobbinRelayRailTwentyThreeStrikeEffect

/-! The full idle array returns at every multiple of 46. With the converter installed, any prescribed eastern half-line still returns exactly, with a computable period independent of the data. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def span (k i : Nat) := 46*Reset.duration k i

theorem idleOrigin (a : Data) (n : Nat) : frame (idle a) (46*n)=idle a := by
  have h : (fun i => phase (a i) (2*n))=a := by
    funext i
    simp only [phase,show (2*n)%2=0 by omega]
    cases a i <;> rfl
  funext j
  rw [frame,idle,show 46*n=23*(2*n) by omega,orbit,h,board,board]
  simp only [Int.zero_add,Int.sub_zero]
  by_cases l : 0≤j
  · rw [if_pos (by omega),if_pos l,show j+↑(23*(2*n):Nat)-↑(23*(2*n):Nat)=j by omega]
  rw [if_neg (by omega),if_neg l,show (↑(23*(2*n):Nat):Int)-1-(j+↑(23*(2*n):Nat))=0-1-j by omega]

theorem idleEcho (a : Data) (t n : Nat) : frame (idle a) (t+46*n)=frame (idle a) t := by
  rw [Nat.add_comm,Ruler.add,idleOrigin]

theorem eastEcho (k : Nat) (a : Data) (t n : Nat) (z : Int) (l : Reset.cut k≤z) :
    frame (active k a) (t+46*n) z=frame (active k a) t z := by
  have e := Reset.outside k a 1281 (by decide)
  by_cases u : Reset.east k≤z
  · have v (r : Nat) : frame (active k a) r z=frame (idle a) r z :=
      Ruler.same e r z (by unfold Reset.east at u;omega)
    rw [v,v,idleEcho]
  let d := (Reset.east k-1-z).toNat
  have g (r : Nat) : frame (active k a) r z=(Reset.word (r%46)).testBit d := by
    have q := Reset.cycle_word e (Reset.wired k a) r d (by unfold d;unfold Reset.cut at l;omega)
    rw [western,show 299*↑(k+5:Nat)+↑r-1-↑d=z+↑r by unfold d;unfold Reset.east at *;omega] at q
    exact q
  rw [g,g,show (t+46*n)%46=t%46 by omega]

theorem returns (k : Nat) (a : Data) (i t m : Nat) (z : Int)
    (l : pin i-9≤z) (u : z≤Reset.cut k+1) :
    frame (active k a) (t+Reset.duration k i*m) z=frame (active k a) t z := by
  have g := Reset.dyadic k a (11*Reset.bound k i-1) z
    (by unfold pin at l;unfold Reset.bound Reset.cut Reset.east;omega) u
  rw [Nat.sub_add_cancel (by unfold Reset.bound;omega : 1≤11*Reset.bound k i)] at g
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact (g _).trans ih

theorem echo (k : Nat) (a : Data) (i t m : Nat) (z : Int) (l : pin i-9≤z) :
    frame (active k a) (t+span k i*m) z=frame (active k a) t z := by
  by_cases e : Reset.cut k≤z
  · rw [span,Nat.mul_assoc,eastEcho k a t _ z e]
  rw [span,Nat.mul_comm 46,Nat.mul_assoc,returns k a i t _ z l (by omega)]

theorem positive (k i : Nat) : 0<span k i := by
  have h : 0<Reset.duration k i := Nat.two_pow_pos _
  unfold span
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
