import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankTrioStrike

/-! Compare two stretches of the same history. The earlier update
uses the same control in both. Its complementary results persist while the entire
lower prefix agrees. A later update toggles in only one stretch
despite identical old target values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio

structure Link (x : Row) (j k u v d : Nat) (action : Bool) : Prop where
  earlier : u+1+(k-j)≤v
  positive : 0<d
  samePrefix : opposed x u j d
  prior : pulse x j u=action ∧ pulse x j (u+d)=action
  written : bit x j (u+1)≠bit x j (u+d+1)
  surviving : bit x j v≠bit x j (v+d)
  old : bit x k v=bit x k (v+d)
  control : pulse x k v=true ∧ pulse x k (v+d)=false
  different : bit x k (v+1)≠bit x k (v+d+1)

variable {x : Row} {s i j k p u v d : Nat}

theorem earlier (h : ∀z : Nat,u≤z → Active x z j (p+p))
    (e : d=p+p ∨ d=p+p+cycle p) : opposed x u j d := by
  intro t l
  have a := h t l
  rcases e with e|e
  · subst d;exact ⟨a.lower,a.flip⟩
  have b := h (t+(p+p)) (by omega)
  have c := h (t+(p+p)+(p+p)) (by omega)
  rw [e,show t+(p+p+cycle p)=t+(p+p)+(p+p)+(p+p) by unfold cycle;omega]
  refine ⟨fun z r => (c.lower z r).trans ((b.lower z r).trans (a.lower z r)),?_⟩
  rw [bit,bit,c.flip,b.flip,a.flip,Bool.not_not]

theorem connect {action : Bool} (h : ∀z : Nat,u≤z → Active x z j (p+p))
    (a : Window x s i j k p) (l : s≤v) (g : u+1+(k-j)≤v)
    (b : pulse x j u=action) (z : Mark x k p v) :
    ∃d : Nat,(d=p+p ∨ d=p+p+cycle p) ∧ Link x j k u v d action := by
  obtain ⟨d,e,f⟩ := matchOld a l
  have r := earlier h e
  have c : pulse x k (v+d)=false := by
    rcases e with e|e
    · rw [e];exact z.2.2
    rw [e,←Nat.add_assoc,pulseAgain a (by omega)]
    exact z.2.2
  have p0 := a.positive
  have nz : 0<d := by unfold cycle at e;omega
  have opposite (t : Nat) (lo : u≤t) : bit x j t≠bit x j (t+d) := by
    rw [(r t lo).2]
    exact (show ∀b : Bool,b≠(!b) by decide) _
  refine ⟨d,e,g,nz,r,⟨b,((r u (Nat.le_refl _)).1 _ (by omega)).trans b⟩,
    ?_,opposite v (by omega),f.symm,⟨z.2.1,c⟩,?_⟩
  · rw [show u+d+1=u+1+d by omega]
    exact opposite _ (by omega)
  rw [operation a l,operation a (u:=v+d) (by omega),f,c,z.2.1,Bool.xor_true,Bool.xor_false]
  exact (show ∀b : Bool,(!b)≠b by decide) _

theorem step {t n : Nat} {w : Nat → Bool} {q : Bool}
    (h : installed x t n w q) (s m : Nat) :
    ∃d : Nat,(d=span (m+2) ∨ d=3*span (m+2)) ∧
      Link x (dest x t (m+2)) (dest x t (m+3)) (launch x t s m) (launch x t s (m+1)) d true := by
  have a := launched h s m
  have b := launched h s (m+1)
  have f (u : Nat) (l : launch x t s m≤u) :
      Active x u (dest x t (m+2)) (span (m+1)+span (m+1)) := by
    rw [←double]
    exact active h (m+2) u (Nat.le_trans a.ready l)
  obtain ⟨d,e,r⟩ := connect f (readyAt h (m+1)) b.ready (separated h s m) a.chosen.2.1 b.chosen
  refine ⟨d,?_,r⟩
  rw [show span (m+2)=span (m+1)+span (m+1) from double _]
  unfold cycle at e
  omega

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Trio
