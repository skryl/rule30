import Rule30.CopperGuardPin
import Rule30.CompassQueueFlarePortReady

/-! If a later strip misses the known band on the east, only its
background crosses the band. Otherwise its nine-bit template starts
within eight cells west or inside the known word. The finite mask in
Crossing allows all possible completions of the visible prefix. -/
namespace Rule30.Copper.GuardPin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000


open Center.Masks (repeatBlock)
abbrev Separated (L : Nat) (p : Int) (n M : Nat) :=
  ∀q : Fin 143,word bit (p-↑L) L=word bit (↑q.val-↑L) L →
    M.testBit (word bit q.val n)=false

abbrev Crossing (L : Nat) (p : Int) (n M : Nat) :=
  ∀e : Fin (n+8),
    let d : Int := ↑e.val-8
    let w : Nat := max L (-d).toNat
    let m : Nat := min n (e.val+1)
    word bit (p-↑w) w=word template (-↑w-d) w →
      M &&& repeatBlock (2^m) (2^word template (-d) m) (n-m)=0

abbrev Excluded (L : Nat) (p : Int) (n M : Nat) :=
  Separated L p n M ∧ Crossing L p n M

variable {x : Row} {s A b p : Int} {n M L : Nat}

theorem behind (h : Band x b p n M) (g : Strip x s A) (u : s≤b-↑L)
    (z : Separated L p n M) (l : b+↑n≤A-9) : False := by
  let q : Fin 143 := ⟨((83+b-(A-9))%143).toNat,by omega⟩
  have a (i : Int) (v : -↑L≤i) (k : i<↑n) : x (b+i)=bit (↑q.val+i) := by
    have y := g.2 (b+i) (by omega) (by omega)
    rw [template,if_pos (by omega)] at y
    exact y.trans (same (by dsimp [q];omega))
  have f : word bit (p-↑L) L=word bit (↑q.val-↑L) L := by
    apply Center.words_equal
    intro j r
    have y := a (-↑L+↑j) (by omega) (by omega)
    rwa [h.1 _ (by omega),show p+(b+(-↑L+↑j)-b)=p-↑L+↑j by omega,
      show (q.val:Int)+(-↑L+↑j)=↑q.val-↑L+↑j by omega] at y
  have v : word x b n=word bit q.val n :=
    Center.words_equal (fun j r => a _ (by omega) (by omega))
  have y := z q f
  rw [←v,h.2] at y
  contradiction

theorem absent {w : Row} {i : Int} {m : Nat} (h : Band x b p n M) (l : m≤n)
    (e : word x b m=word w i m)
    (z : M &&& repeatBlock (2^m) (2^word w i m) (n-m)=0) : False := by
  have y := congrArg (fun r => Nat.testBit r (word x b n)) z
  dsimp only at y
  rw [Nat.testBit_and,h.2,Bool.true_and,Center.Masks.repeat_bit,Nat.testBit_two_pow,
      ←Nat.pow_add,Nat.add_sub_of_le l,decide_eq_true (short x b n),Bool.true_and,
      Port.shrink _ _ _ _ l,e,decide_eq_true rfl,Nat.zero_testBit] at y
  contradiction

theorem overlap (h : Band x b p n M) (g : Strip x s A) (u : s≤b-↑L)
    (z : Crossing L p n M) (l : A-9<b+↑n) (r : b<A) : False := by
  let e : Fin (n+8) := ⟨(A-1-b).toNat,by omega⟩
  let d : Int := ↑e.val-8
  let w : Nat := max L (-d).toNat
  let m : Nat := min n (e.val+1)
  have ed : d=A-9-b := by dsimp [d,e];omega
  have g₁ := g.1
  have f : word bit (p-↑w) w=word template (-↑w-d) w := by
    apply Center.words_equal
    intro j v
    have y := g.2 (b-↑w+↑j) (by unfold w;omega) (by omega)
    rwa [h.1 _ (by omega),show p+(b-↑w+↑j-b)=p-↑w+↑j by omega,
      show b-↑w+↑j-(A-9)= -↑w-d+↑j by omega] at y
  have a : word x b m=word template (-d) m := by
    apply Center.words_equal
    intro j v
    have y := g.2 (b+↑j) (by omega) (by unfold m at v;unfold d at ed;omega)
    rwa [show b+↑j-(A-9)= -d+↑j by omega] at y
  exact absent h (show m≤n by unfold m;omega) a (z e f)

theorem exclude (h : Band x b p n M) (z : Excluded L p n M) (u : s≤b-↑L) :
    ¬Strip x s A := by
  intro g
  by_cases l : A≤b
  · exact pure h.1 g l
  by_cases r : b+↑n≤A-9
  · exact behind h g u z.1 r
  exact overlap h g u z.2 (by omega) (by omega)

end Rule30.Copper.GuardPin
