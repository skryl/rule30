import Rule30.GridRevisitPhaseForkXorLoop

/-!
The eastern query supplies one register bit. The western operand
stream is independent. Setting all but finitely many operands to zero
gives exactly the same 11,022-cell western background for every run.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Fetch (Idle Signal)

def band (p : Nat) (b : Bool) (n : Nat) : Bool :=
  if n<1194 then (body true p).testBit (1193-n)
  else if n<4773 then (slab b (p+13)).testBit (4772-n)
  else (bits pad (p+13)).testBit (5510-n)

def stock (f : Bits) : Row := fun i =>
  let n := (-1-i).toNat
  band (24+85*(n/5511)) (f (n/5511)) (n%5511)

def machine (q w f : Bits) := launch 0 (stock f) q w
def operand (n : Nat) : Int := -3544-5511*↑n
def first (k : Nat) := 12326+9180*k

variable {q w f : Bits} {k : Nat}

theorem band_rephase {p r : Nat} (h : p%34=r%34) (b : Bool) (n : Nat) :
    band p b n=band r b n := by
  have g : (p+13)%34=(r+13)%34 := by omega
  have y : bits pad (p+13)=bits pad (r+13) := by
    unfold pad
    simp only [bits,Tile.slab,g,
      show (p+13+Tile.rest.shift)%34=(r+13+Tile.rest.shift)%34 by omega,
      show (p+13+Tile.rest.shift+Tile.rest.shift)%34=
        (r+13+Tile.rest.shift+Tile.rest.shift)%34 by omega]
  rw [band,band,body,body,h,slab,slab,g,y]

theorem left (q w f : Bits) (m : Nat) (h : ∀ n,m≤n → f n=false)
    (i : Int) (l : i< -5511*↑m) :
    machine q w f i=stock (fun _ => false) i := by
  rw [machine,Fork.west _ _ _ _ _ (by omega),stock,stock]
  rw [h _ (by omega)]

theorem periodic (i : Int) (l : i<0) :
    stock (fun _ => false) (i-11022)=stock (fun _ => false) i := by
  dsimp only [stock]
  rw [show (-1-(i-11022)).toNat%5511=(-1-i).toNat%5511 by omega]
  exact band_rephase (by omega) _ _

theorem right (q w f : Bits) (m : Nat)
    (h : ∀ n,m≤n → q n=false ∧ w n=false) (i : Int) (l : home 0 (m+1)≤i) :
    machine q w f i=(record false).testBit ((i-3159).toNat%12226) := by
  simpa [machine] using Fork.east 0 (stock f) q w m h i l

theorem installed (q w f : Bits) : Stream (machine q w f) 0 24 f := by
  intro n
  refine ⟨⟨?_,trivial⟩,?_,?_⟩
  · intro i l
    change i<1194 at l
    rw [show span true=1194 by rfl,machine,Fork.west _ _ _ _ _ (by omega),stock]
    rw [show (-1-((0:Int)-5511*↑n-↑(1194:Nat)+↑i)).toNat/5511=n by omega,
      show (-1-((0:Int)-5511*↑n-↑(1194:Nat)+↑i)).toNat%5511=1193-i by omega,
      band,if_pos (by omega),show 1193-(1193-i)=i by omega]
  · intro i l
    rw [machine,Fork.west _ _ _ _ _ (by omega),stock]
    rw [show (-1-((0:Int)-5511*↑n-1194-3579+↑i)).toNat/5511=n by omega,
      show (-1-((0:Int)-5511*↑n-1194-3579+↑i)).toNat%5511=4772-i by omega,
      band,if_neg (by omega),if_pos (by omega),show 4772-(4772-i)=i by omega]
  intro i l
  change i<738 at l
  rw [show width pad=738 by rfl,machine,Fork.west _ _ _ _ _ (by omega),stock]
  rw [show (-1-((0:Int)-5511*↑n-1194-3579-↑(738:Nat)+↑i)).toNat/5511=n by omega,
    show (-1-((0:Int)-5511*↑n-1194-3579-↑(738:Nat)+↑i)).toNat%5511=5510-i by omega,
    band,if_neg (by omega),if_neg (by omega),show 5510-(5510-i)=i by omega]

set_option exponentiation.threshold 4000 in
theorem pin (q w f : Bits) (n : Nat) : machine q w f (operand n)=f n := by
  have g := (installed q w f n).2.1 1229 (by decide)
  rw [show (0:Int)-5511*↑n-1194-3579+↑(1229:Nat)=operand n by unfold operand;omega] at g
  rw [g,slab]
  have z : (24+85*n+13)%34=3 ∨ (24+85*n+13)%34=20 := by omega
  rcases z with z|z <;> rw [z] <;> cases f n <;> decide +kernel

theorem begin (w f : Bits) (h : Delay.Latch.First q k) :
    Live (frame (machine q w f) (first k)) (-1194) (w k) f := by
  have a : Signal (machine q w f) 0 24 (11826+9180*k) (w k) := Fork.active _ _ _ h
  have z := (installed q w f).enter a
  rwa [show 11826+9180*k+500=first k by unfold first;omega,
    show (0:Int)-1194= -1194 by decide] at z

theorem absent (w f : Bits) (h : ∀n,q n=false) (n t : Nat) :
    Border (frame (machine q w f) t) (0-5511*↑n) (24+85*n+t) := by
  have a : Idle (machine q w f) 0 24 (t+1) := fun i _ => Fork.absent _ _ _ h _
  have v (m : Nat) : Idle (machine q w f) (0-5511*↑m) (24+85*m) (t+1) := by
    induction m with
    | zero => simpa using a
    | succ m ih =>
      rw [show (0:Int)-5511*↑(m+1:Nat)=0-5511*↑m-5511 by omega,
        show 24+85*(m+1)=24+85*m+85 by omega]
      exact ((installed q w f m).wait ih).2
  exact v n t (by omega)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Xor
