import Rule30.HiddenFollowTables
import Rule30.HiddenTileRestartGrowth

/-!
On any orbit with highs arbitrarily far east and arbitrarily late,
every ray hosts live gates with either prescribed address value
infinitely often. The view function just recodes the address in
a local label. The orbit never changes.
-/
namespace Rule30.HiddenFollow.Running
open HiddenTile HiddenTile.Relay
open Ruler (frame)

variable {x : Row} {j : Int} {b : Bool} {u w n : Nat}

def Gate.Live (g : Gate) (x : Row) (j : Int) :=
  ∃ n w, Strip x (j+1) n w ∧ g.Valid n w

private def view (x : Row) (j : Int) (b : Bool) : Row :=
  fun i => x i ^^ (b && decide (i=j))

private noncomputable def word (x : Row) (j : Int) (b : Bool) (n : Nat) :=
  Classical.choose (Restart.packed (view x j b) j n)

private theorem label (x : Row) (j : Int) (b : Bool) (n : Nat) :
    word x j b n<2^n ∧ Strip (view x j b) j n (word x j b n) :=
  Classical.choose_spec (Restart.packed (view x j b) j n)

private theorem unique (p : Strip (view x j b) j n w) :
    word x j b n=w%2^n := by
  obtain ⟨l,h⟩ := label x j b n
  have q := p.trim (m:=n) (Nat.le_refl n) rfl
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases g : i<n
  · rw [←h i g,←q i g]
  have z : 2^n≤2^i := Nat.pow_le_pow_right (n:=2) (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l z),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt w (Nat.two_pow_pos n)) z)]

private theorem extend (x : Row) (j : Int) (b : Bool) (n : Nat) :
    ∃ q : Fin 4, word x j b (n+2)=word x j b n+2^n*q.val := by
  obtain ⟨l,h⟩ := label x j b (n+2)
  have z : word x j b n=word x j b (n+2)%2^n :=
    unique (fun i a => h i (by omega))
  rw [Nat.pow_add] at l
  rw [z]
  exact ⟨⟨_,Nat.div_lt_of_lt_mul l⟩,(Nat.mod_add_div _ _).symm⟩

private theorem edge (x : Row) (j : Int) (b : Bool) (n t : Nat) :
    ∃ q : Fin 4, word (frame x (t+1)) j b n=
      tick (word (frame x t) j b n+2^n*q.val)%2^n := by
  obtain ⟨q,e⟩ := extend (frame x t) j b n
  refine ⟨q,?_⟩
  rw [←e]
  apply unique
  intro i hi
  have a := (label (frame x t) j b (n+2)).2
  rw [tick_bit,←a i (by omega),←a (i+1) (by omega),←a (i+2) (by omega)]
  simp only [view,advance,localRule,show j+↑(i+1)=j+↑i+1 by omega,
    show j+↑(i+2)=j+↑i+2 by omega,decide_eq_false (show j+↑i+1≠j by omega),
    decide_eq_false (show j+↑i+2≠j by omega),Bool.and_false,Bool.xor_false]
  exact (show ∀ d f c : Bool, ((d ^^ f) ^^ c)=((d ^^ c) ^^ f) by decide) _ _ _

private theorem least (f : Nat → Nat) (s : Nat) :
    ∃ t, s≤t ∧ ∀ u, s≤u → f t≤f u := by
  suffices ∀ n t, s≤t → f t=n → ∃ v, s≤v ∧ ∀ u, s≤u → f v≤f u from
    this _ s (Nat.le_refl _) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro t l e
    by_cases h : ∃ u, s≤u ∧ f u<n
    · obtain ⟨u,g,b⟩ := h
      exact ih _ b _ g rfl
    exact ⟨t,l,fun u g => Nat.le_of_not_gt (fun a => h ⟨u,g,by omega⟩)⟩

/-- There is a high arbitrarily far east and arbitrarily late. -/
def Persistent (x : Row) :=
  ∀ j : Int, ∀ u : Nat, ∃ i t, j≤i ∧ u≤t ∧ frame x t i=true

theorem Persistent.often (h : Persistent x) (j : Int) (u : Nat) :
    ∃ t, u≤t ∧ frame x t j=true := by
  apply Classical.byContradiction
  intro g
  have z (n : Nat) (t : Nat) (b : u≤t) : frame x t (j+↑n)=false := by
    induction n generalizing t with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero]
      cases e : frame x t j
      · rfl
      exact False.elim (g ⟨_,b,e⟩)
    | succ n ih =>
      have f := ih (t+1) (by omega)
      rw [advance,localRule,ih t b] at f
      rw [show j+↑(n+1)=j+↑n+1 by omega]
      cases q : frame x t (j+↑n+1)
      · rfl
      rw [q] at f
      contradiction
  obtain ⟨i,t,l,s,q⟩ := h j u
  have a := z (i-j).toNat t s
  rw [show j+↑(i-j).toNat=i by omega,q] at a
  contradiction

private def Carries (x : Row) (j : Int) (b : Bool) (s : Nat) (a : Layer) :=
  ∃ t, s≤t ∧ ∀ u, t≤u → ∃ i : Fin a.count, word (frame x u) j b a.width=a.point i.val

private theorem initial (x : Row) (j : Int) (b : Bool) (s : Nat) :
    Carries x j b s layer4 := by
  refine ⟨s,Nat.le_refl _,fun u _ => ?_⟩
  have z : word (frame x u) j b layer4.width<16 := (label _ _ _ _).1
  exact ⟨⟨_,z⟩,(start ⟨_,z⟩).symm⟩

private theorem decode {a : Layer} (l : 0<a.width)
    (c : a.Check (word x j b a.width)) (e : a.code (word x j b a.width)≥65536) :
    x j=b ∧ ∃ g : Gate, g.Live x j := by
  rw [Layer.Check,if_pos e] at c
  have u := (label x j b a.width).2
  have q := u 0 l
  rw [c.1,Int.natCast_zero,Int.add_zero,view,decide_eq_true (Eq.refl j),Bool.and_true] at q
  refine ⟨(show ∀ v z : Bool, (v ^^ z)=false → v=z by decide) _ _ q,
    _,_,_,?_,c.2⟩
  intro i hi
  rw [Nat.testBit_div_two,←u (i+1) (by omega),view,
    decide_eq_false (show j+↑(i+1)≠j by omega),Bool.and_false,Bool.xor_false,
    show j+1+↑i=j+↑(i+1) by omega]

private theorem pass {a d : Layer} {s : Nat}
    (bad : ¬∃ u g, s≤u ∧ frame x u j=b ∧ Gate.Live g (frame x u) j)
    (c : Carries x j b s a) (e : Extension a d) : Carries x j b s d := by
  obtain ⟨t,l,h⟩ := c
  let value (u : Nat) := word (frame x u) j b d.width
  let rank (u : Nat) := d.rank (value u)
  obtain ⟨v,m,low⟩ := least rank t
  have step (u : Nat) (w : v≤u) (z : rank u=rank v) :
      rank (u+1)=rank v ∧ d.Core (value u) := by
    obtain ⟨i,f⟩ := h u (by omega)
    obtain ⟨q,g⟩ := extend (frame x u) j b a.width
    have check : d.Check (value u) := by
      dsimp only [value]
      rw [e.1,g,f]
      exact e.2 i q
    have unmarked : ¬d.code (value u)≥65536 := by
      intro k
      obtain ⟨p,r,w⟩ := decode (a:=d) (by rw [e.1];omega) check k
      exact bad ⟨u,r,by omega,p,w⟩
    rw [Layer.Check,if_neg unmarked] at check
    obtain ⟨r,y⟩ := edge x j b d.width u
    have eq := check r
    dsimp only [value] at eq
    rw [←y] at eq
    change rank (u+1)<rank u ∨ rank (u+1)=rank u ∧ d.Core (value u) at eq
    have p := low (u+1) (by omega)
    rcases eq with a|a
    · omega
    exact ⟨a.1.trans z,a.2⟩
  have stable (n : Nat) : rank (v+n)=rank v := by
    induction n with
    | zero => rfl
    | succ n ih => exact (step _ (by omega) ih).1
  refine ⟨v,by omega,fun u a => ?_⟩
  have z := stable (u-v)
  rw [show v+(u-v)=u by omega] at z
  obtain ⟨p,r⟩ := (step u a z).2
  exact ⟨⟨_,p⟩,r.symm⟩

/-- The address value and start time are arbitrary. No phase changes,
    reinitialization or hypotheses on the current target are needed. -/
theorem Persistent.request (h : Persistent x) (j : Int) (b : Bool) (s : Nat) :
    ∃ u g, s≤u ∧ frame x u j=b ∧ Gate.Live g (frame x u) j := by
  apply Classical.byContradiction
  intro bad
  have a := pass bad (initial x j b s) checked6
  have c := pass bad a checked8
  have d := pass bad c checked10
  have e := pass bad d checked12
  have f := pass bad e checked14
  have g := pass bad f checked16
  obtain ⟨t,_,z⟩ := pass bad g checked18
  obtain ⟨u,l,q⟩ := h.often (j+8) t
  obtain ⟨i,r⟩ := z u l
  have v := (label (frame x u) j b layer18.width).2 8 (by decide)
  rw [r,Nat.testBit_lt_two_pow (narrow i),view,decide_eq_false (show j+↑(8:Nat)≠j by omega),
    Bool.and_false,Bool.xor_false,show j+↑(8:Nat)=j+8 by omega,q] at v
  contradiction

end Rule30.HiddenFollow.Running
