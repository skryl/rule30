import Rule30.CompassGrowthCounterRacePairTagNandField

/-!
A common boundary proves independence of the input halves through
the entire inverse construction. The same uniqueness argument gives
the finite strip needed to certify quiet passage at the detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Nand
open Queue.Flare (bit)
open Cancel (meet)

variable {n m d k t : Nat} {x y : Bool}

private def ray (n : Nat) (y : Bool) (d k : Nat) :=
  run (field n false y) (tick n-d) (10-↑d-↑k)

private def Good (p : Nat → Nat → Bool) (d k : Nat) :=
  localRule (p (d+1) k) (p (d+1) (k-1)) (p (d+1) (k-2))=p d k

private theorem evolution (l : d<tick n) (a : 2≤k) : Good (ray n y) d k := by
  unfold Good ray
  rw [show tick n-d=tick n-(d+1)+1 by omega,run,step,
    show (10:Int)-↑d-↑k-1=10-↑(d+1:Nat)-↑k by omega,
    show (10:Int)-↑d-↑k+1=10-↑(d+1:Nat)-↑(k-2:Nat) by omega,
    show (10:Int)-↑d-↑k=10-↑(d+1:Nat)-↑(k-1:Nat) by omega]

private theorem unique (p : Nat → Nat → Bool)
    (init : ∀k,2≤k → k<m → ray n y 0 k=p 0 k)
    (right : ∀e≤d,0<e → ∀k<2,ray n y e k=p e k)
    (h : ∀e<d,∀k<m,2≤k → Good p e k) (a : d≤tick n)
    (b : k<m) (l : d=0 → 2≤k) : ray n y d k=p d k := by
  induction d generalizing k with
  | zero => exact init _ (l rfl) b
  | succ d ih =>
    induction k using Nat.strongRecOn with
    | ind k before =>
      by_cases u : k<2
      · exact right _ (by omega) (by omega) _ u
      have q := evolution (y:=y) (n:=n) (d:=d) (k:=k) (by omega) (by omega)
      have t := h d (by omega) k b (by omega)
      have f := ih (k:=k) (fun _ g => right _ (by omega)) (fun _ g => h _ (by omega))
        (by omega) b (by omega)
      unfold Good at q t
      rw [before (k-1) (by omega) (by omega) (by omega),
        before (k-2) (by omega) (by omega) (by omega),f] at q
      exact (show ∀x y a b c,localRule x a b=c → localRule y a b=c → x=y
        by decide) _ _ _ _ _ q t

private theorem at_zero (e : 2≤k) :
    ray n y 0 k=if k=2 then false else bit (87-↑k) := by
  rw [ray,Nat.sub_zero,arrives,pointIn,Growth.replace]
  by_cases l : k=2
  · rw [if_pos (by omega),if_pos l]
  rw [if_neg (by omega),if_neg l]
  have q := initial n y
  by_cases b : k≥5
  · rw [q.pure _ (by omega)]
    apply Queue.Flare.same
    unfold Cancel.color
    omega
  rcases show k=3 ∨ k=4 by omega with rfl|rfl
  · exact q.loaded.seven.trans (by decide)
  exact q.loaded.six.trans (by decide)

theorem strip_read (y : Bool) (a : t+d=tick n) (l : d≤10) (b : k<13)
    (u : d=0 → 2≤k) :
    run (field n false y) t (10-↑d-↑k)=cell d k := by
  rw [show t=tick n-d by omega]
  apply unique cell _ _ _ (by omega) b u
  · intro i v p
    rw [at_zero v]
    exact (by decide +kernel : ∀r : Fin 13,2≤r.val →
      (if r.val=2 then false else bit (87-↑r.val))=cell 0 r.val)
      ⟨i,p⟩ v
  · intro e g p j h
    exact boundary y (show tick n-e+e=tick n by omega) p (by omega) h
  intro e g j h v
  exact (by unfold Good;decide +kernel : ∀s : Fin 10,∀r : Fin 13,2≤r.val → Good cell s.val r.val)
    ⟨e,by omega⟩ ⟨j,h⟩ v

theorem shared (n : Nat) (j : Int) (a : j≤8-↑(tick n)) :
    field n false true j=field n false false j := by
  let k := ((10:Int)-↑(tick n)-j).toNat
  have f : ray n true (tick n) k=ray n false (tick n) k := by
    apply unique (m:=k+1) (ray n false) _ _ _ (by omega) (by omega) (by unfold k;omega)
    · intro i e _
      rw [at_zero e,at_zero e]
    · intro e l h i b
      by_cases p : e≤10
      · unfold ray
        rw [boundary _ (Nat.sub_add_cancel l) h p b,boundary _ (Nat.sub_add_cancel l) h p b]
      unfold ray
      rw [untouched (by omega) (by omega),untouched (by omega) (by omega),
        seed,if_pos rfl,seed,if_neg (by decide)]
      exact low_wire (by rw [tick_eq];omega) (by omega)
    intro e l i _ h
    exact evolution l h
  rw [ray,ray,Nat.sub_self,show (10:Int)-↑(tick n)-↑k=j by unfold k;omega] at f
  exact f

theorem eastern (n : Nat) (x : Bool) :
    field n x false (wire n)=false ∧ field n x true (wire n)=true ∧
    ∀j,j≠wire n → field n x true j=field n x false j := by
  have r (b : Bool) (j : Int) (g : 8-↑(tick n)<j) :
      field n x b j=seed n (some b) j := untouched (t:=0) (by omega) (by omega)
  have g : 8-↑(tick n)<wire n := by unfold wire head;omega
  rw [r _ _ g,r _ _ g]
  refine ⟨(single n).1,(single n).2.1,?_⟩
  intro j h
  by_cases e : 8-↑(tick n)<j
  · rw [r _ _ e,r _ _ e]
    exact (single n).2.2 j h
  cases x
  · exact shared n j (by omega)
  exact (single n).2.2 j h

theorem independent (n : Nat) (x y : Bool) (j : Int) :
    (j<0 → field n x y j=field n x false j) ∧
    (0≤j → field n x y j=field n true y j) := by
  constructor
  · intro h
    cases y
    · rfl
    exact (eastern n x).2.2 _ (by unfold wire head;omega)
  intro h
  exact untouched (x:=x) (y:=y) (n:=n) (t:=0) (j:=j) (by omega)
    (by rw [tick_eq];unfold meet Cancel.base;omega)

end Nand

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
