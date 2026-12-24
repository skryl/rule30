import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTripleFanChainChoose

/-! Identify the latest instant at which the sender acquired
a full interaction among all its lower inputs. Between that
write and departure no intervening command has full degree. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain

def correction (n t u w : Nat) := state n t w ^^ state n u w

structure Fresh (n b u : Nat) : Prop where
  active : ready n≤b
  before : b<u
  recent : u≤b+4
  prior : full n b=false
  action : demand n b=true
  held : ∀t : Nat,b<t → t≤u → full n t=true
  intervening : ∀t : Nat,b<t → t<u → demand n t=false
  even : total (correction n (b+1) u) (count n)=false

private theorem last (f : Nat → Bool) (a b : Nat) (l : a≤b)
    (e : f a=false) (g : f b=true) :
    ∃r : Nat,a≤r ∧ r<b ∧ f r=false ∧ ∀v : Nat,r<v → v≤b → f v=true := by
  induction l with
  | refl => rw [e] at g;contradiction
  | step l ih =>
    rename_i t
    cases h : f t with
    | false =>
      refine ⟨t,l,by omega,h,?_⟩
      intro v a k
      rwa [show v=t+1 by omega]
    | true =>
      obtain ⟨r,c,d,p,b⟩ := ih h
      refine ⟨r,c,by omega,p,?_⟩
      intro v a k
      by_cases y : v=t+1
      · rwa [y]
      exact b v a (by omega)

theorem fresh (n u : Nat) (l : ready n+4≤u) (g : full n u=true) :
    ∃b : Nat,Fresh n b u := by
  have h := polarity n (u-4) (by omega)
  rw [Nat.sub_add_cancel (by omega),g] at h
  have y := (show ∀a : Bool,true=(!a) → a=false by decide) _ h
  obtain ⟨b,a,c,d,e⟩ := last (full n) (u-4) u (by omega) y g
  have f := e _ (show b<b+1 by omega) c
  refine ⟨b,by omega,c,by omega,d,?_,e,?_,?_⟩
  · rw [delta _ _ (by omega),d,f]
    rfl
  · intro t z k
    rw [delta _ _ (by omega),e t z (by omega),e (t+1) (by omega) k]
    rfl
  change total (fun w => state n (b+1) w ^^ state n u w) (count n)=false
  rw [add]
  change (full n (b+1) ^^ full n u)=false
  rw [f,g]
  rfl

theorem stored (n t u w : Nat) (c e : Bool) (h : Nat) (l : ready n≤t) (g : ready n≤u) :
    state n u (word n w c e h)=
      (state n t (word n w c e h) ^^ correction n t u w) := by
  rw [(key _ _ _ _ _ _ l).1,(key _ _ _ _ _ _ g).1,correction]
  exact (show ∀a b c : Bool,(b ^^ c)=(a ^^ c ^^ (a ^^ b)) by decide) _ _ _

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Triple.Fan.Chain
