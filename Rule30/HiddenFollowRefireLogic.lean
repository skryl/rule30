import Rule30.HiddenFollowRefirePivot

/-!
The new phase controls every later panel. In particular the sum
and carry of a *computed* bit and the next tape symbol occur on
the same row at adjacent physical sites.
-/
namespace Rule30.HiddenFollow.Loop.Refire.Gate
open HiddenTile HiddenTile.Relay
open Ruler (frame)

def tapTick (g : Gate) (n i : Nat) := g.start+68*n+(tap i).1

def tapSite (g : Gate) (n i : Nat) : Int :=
  g.origin+↑g.start-78-10*↑n+↑(tap i).1+↑(tap i).2

theorem waiting (g : Gate) (a b : Bool) (w : Data) (l : g.result a b=true)
    (n t : Nat) (m : t<17) :
    Cold (frame (g.row a b w) (g.start+68*n+t)) (g.origin-78*↑n) (fun i => w (i+n)) (51+t) := by
  cases n with
  | zero =>
    have z : g.start+68*0+t≤g.second a b := by rw [second,l];change _≤g.start+17;omega
    have r := (g.again a b w).1.lower (g.idle a b w) z
    have e : (50+(g.start+68*0+t))%17=(51+t)%17 := by cases g <;> simp [start] <;> omega
    rw [Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact rephase r e
  | succ n =>
    have q := ((g.forever a b w n).strip (51+t) (by omega)).1
    rw [←Ruler.add,second,l,show g.start+17*true.toNat+68*n+(51+t)=
      g.start+68*(n+1)+t by change g.start+17+68*n+(51+t)=_;omega,
      show g.origin-78*(n:Int)-78=g.origin-78*↑(n+1:Nat) by omega] at q
    have d : Relay.tail (fun i => w (i+n))=(fun i => w (i+(n+1))) := by
      funext i
      rw [Relay.tail,show i+1+n=i+(n+1) by omega]
    rwa [d] at q

theorem all (g : Gate) (a b : Bool) (w : Data) (n i : Nat) (l : i<16) :
    run (g.row a b w) (g.tapTick n i) (g.tapSite n i)=truth i (g.result a b) (w n) := by
  let t := (tap i).1
  let k := (tap i).2
  obtain ⟨_,u,_,_,f⟩ := panel (g.result a b) (w n) ⟨i,l⟩
  dsimp only at u f
  rw [tapTick,tapSite,show g.origin+↑g.start-78-10*(n:Int)+↑(tap i).1+↑(tap i).2=
    (g.origin-78*↑n-78+↑k)+↑(g.start+68*n+(tap i).1:Nat) by unfold k;omega,←frame]
  by_cases r : t<delay (g.result a b)
  · rw [if_pos r] at f
    have e : g.result a b=true := by
      cases h : g.result a b
      · rw [h] at r;exact False.elim (Nat.not_lt_zero _ r)
      rfl
    rw [e] at r
    have q := lower (g.waiting a b w e n t r)
    rw [Nat.zero_add] at q
    exact (q k f.1).trans f.2
  rw [if_neg r] at f
  have v : t-delay (g.result a b)≤68 := by unfold t;omega
  have q := ((g.forever a b w n).strip (t-delay (g.result a b)) v).2
  rw [←Ruler.add,show g.second a b+68*n+(t-delay (g.result a b))=g.start+68*n+(tap i).1 by
    unfold second delay t at *;omega,Nat.zero_add] at q
  have d := common f.2.1 q
  exact (d k (Nat.lt_of_add_lt_add_left f.1)).trans f.2.2

theorem add (g : Gate) (a b : Bool) (w : Data) (n : Nat) :
    let z := run (g.row a b w) (g.start+11+68*n)
    let j := g.origin+↑g.start+9-10*↑n
    z (j-1)=(g.result a b && w n) ∧ z j=(g.result a b ^^ w n) := by
  have x := g.all a b w n 1 (by decide)
  have y := g.all a b w n 6 (by decide)
  rw [tapTick,tapSite,show tap 1=(11,75) by rfl] at x
  rw [tapTick,tapSite,show tap 6=(11,76) by rfl] at y
  dsimp only at x y ⊢
  rw [show g.start+11+68*n=g.start+68*n+11 by omega,
    show g.origin+↑g.start+9-10*(n:Int)-1=g.origin+↑g.start-78-10*↑n+↑(11:Nat)+↑(75:Nat) by omega,
    show g.origin+↑g.start+9-10*(n:Int)=g.origin+↑g.start-78-10*↑n+↑(11:Nat)+↑(76:Nat) by omega]
  exact ⟨x.trans ((show ∀ a b : Bool, truth 1 a b=(a && b) by decide) _ _),
    y.trans ((show ∀ a b : Bool, truth 6 a b=(a ^^ b) by decide) _ _)⟩

end Rule30.HiddenFollow.Loop.Refire.Gate
