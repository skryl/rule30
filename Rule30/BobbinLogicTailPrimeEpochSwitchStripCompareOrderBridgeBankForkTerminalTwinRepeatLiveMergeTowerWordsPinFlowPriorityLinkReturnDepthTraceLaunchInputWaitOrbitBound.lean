import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveMergeTowerWordsPinFlowPriorityLinkReturnDepthTraceLaunchInputWaitOrbitEvent

/-! If one waiting threshold is impossible, every address
and a fixed number of cells beyond it fit in one bounded
prefix. An explicit finite search then suffices for the
occurrence of any test on those data. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit

def Blocked (z : Row) (t : Nat) := ∀n : Nat,¬Long z n t

def ReadTest (P : Row → Prop) (w : Nat) := ∀x : Row,P x →
  ∃d : Nat,Mark x d ∧ ∀y : Row,Prefix y x (d+w) → P y

def Within (z : Row) (P : Row → Prop) (limit : Nat) :=
  ∃n : Nat,n<limit ∧ P (entry z n)

variable {x y z : Row} {t w d : Nat} {P : Row → Prop}

theorem localTest (f : ReadTest P w) : Local P := by
  intro x a
  obtain ⟨d,_,g⟩ := f x a
  exact ⟨d+w,g⟩

theorem dichotomy (z : Row) : Deep z ∨ ∃t : Nat,Blocked z t := by
  by_cases p : Deep z
  · exact Or.inl p
  have q := Classical.not_forall.mp p
  obtain ⟨t,f⟩ := q
  exact Or.inr ⟨t,fun n g => f ⟨n,g⟩⟩

theorem short (h : Controller z) (b : Blocked z t) (n : Nat)
    (g : Mark (entry z n) d) : d≤2*t := by
  by_cases l : d≤2*t
  · exact l
  exact False.elim (b n ((before (returnAt h n)).mpr (fun i a u =>
    g.clear _ a (by omega))))

theorem bounded (h : Controller z) (b : Blocked z t) (n : Nat) :
    ∃d : Nat,d≤2*t ∧ Mark (entry z n) d := by
  by_cases p : ∃d : Nat,d≤2*t ∧ Mark (entry z n) d
  · exact p
  refine False.elim (b n ((before (returnAt h n)).mpr ?_))
  intro i l u
  cases e : entry z n (atDepth i) with
  | false => rfl
  | true =>
    obtain ⟨j,a,q,v,f⟩ := Depth.first _ l e
    exact False.elim (p ⟨j,by omega,a,v,f⟩)

theorem capture (h : Controller z) (b : Blocked z t) (f : ReadTest P w)
    {n : Nat} (g : P (entry z n)) (v : Prefix y (entry z n) (2*t+w)) : P y := by
  obtain ⟨d,q,a⟩ := f _ g
  have l := short h b n q
  exact a _ (reduce v (by omega))

theorem multiple (h : Controller z) (n d m : Nat) :
    Prefix (entry z (n+2^d*m)) (entry z n) d := by
  rw [Nat.add_comm,← sum]
  exact carry (back h m d) n

theorem periodic (h : Controller z) (b : Blocked z t) (f : ReadTest P w)
    (n m : Nat) : P (entry z (n+2^(2*t+w)*m)) ↔ P (entry z n) := by
  have a := multiple h n (2*t+w) m
  exact ⟨fun g => capture h b f g (fun i l => (a i l).symm),
    fun g => capture h b f g a⟩

theorem search (h : Controller z) (b : Blocked z t) (f : ReadTest P w) :
    Occurs z P ↔ Within z P (2^(2*t+w)) := by
  constructor
  · rintro ⟨n,a⟩
    let p := 2^(2*t+w)
    have g := periodic h b f (n%p) (n/p)
    rw [Nat.mod_add_div] at g
    exact ⟨_,Nat.mod_lt n (Nat.pow_pos (by decide)),g.mp a⟩
  exact fun ⟨n,_,g⟩ => ⟨n,g⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Trace.Launch.Input.Wait.Orbit
