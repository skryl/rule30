import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeat

/-! A contact and a long enough interval to expose both possible
target addresses. No agreement with a full western reference
prefix is needed. Only the incoming pair has to match. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray Agree)

def zone (x y : Row) (k : Int) := ∀i : Int,58273≤i → i≤k → x i=y i

def interior (x y : Row) := zone x y 58287

def loaded (x : Row) (q : Bool) := interior x (tape (ref q))

def port (x : Row) (t : Nat) := (ray x t 58271,ray x t 58272)

def rest := delay 0+16

def span := 32+rest

def pulse (c : Command) (t : Nat) :=
  if t<32 then port (starts c false) t else port (tape low) (t-32)

def receives (x : Row) (c : Command) := ∀t : Nat,t<span → port x t=pulse c t

theorem read {x : Row} {q : Bool} (s : loaded x q) : x 58287=q :=
  (s 58287 (by decide) (by decide)).trans (targetBit q)

theorem step {x y : Row} {t : Nat} {k : Int} (s : zone x y k)
    (p : ∀u : Nat,u<t → port x u=port y u) :
    zone (ray x t) (ray y t) k := by
  induction t with
  | zero => exact fun i l h => by simpa [ray,Rule30.run] using s i l h
  | succ t ih =>
    have e := p t (by omega)
    rw [port,port,Prod.mk.injEq] at e
    have w (j : Int) (a : 58271≤j) (b : j≤k) : ray x t j=ray y t j := by
      by_cases f : j=58271
      · exact f ▸ e.1
      by_cases g : j=58272
      · exact g ▸ e.2
      exact ih (fun u h => p u (by omega)) j (by omega) b
    intro i l h
    rw [Carrier.advance,Carrier.advance,w _ (by omega) (by omega),
      w _ (by omega) (by omega),w _ (by omega) (by omega)]

variable {x : Row} {q : Bool} {c : Command}

theorem reload (s : loaded x q) (p : receives x c) :
    loaded (ray x 32) (apply c q) := by
  have a : interior x (starts c q) :=
    fun i l h => (s i l h).trans (untouched c q i l h).symm
  have b (u : Nat) (l : u<32) : port x u=port (starts c q) u := by
    rw [p _ (Nat.lt_of_lt_of_le l (by unfold span;omega)),pulse,if_pos l,port,port,
      (independent c q).after u 58271 (by decide),(independent c q).after u 58272 (by decide)]
  exact fun i l h => (step (k:=58287) a b i l h).trans (returns c q i h)

theorem follow (s : loaded x q) (p : receives x c) (t : Nat) (h : t≤rest) :
    interior (ray (ray x 32) t) (ray (tape (ref (apply c q))) t) := by
  apply step (k:=58287) (reload s p)
  intro u l
  have f := (samePrefix (apply c q)).after u
  rw [port,port,←Carrier.add,Prod.mk.injEq]
  have g : port x (32+u)=port (tape low) u := by
    rw [p _ (by unfold span;omega),pulse,if_neg (by omega),Nat.add_sub_cancel_left]
  rw [port,port,Prod.mk.injEq] at g
  exact ⟨g.1.trans (f _ (by decide)),g.2.trans (f _ (by decide))⟩

theorem repeatable (s : loaded x q) (p : receives x c) :
    loaded (ray x span) (apply c q) := by
  intro i l h
  rw [span,Carrier.add,follow s p rest (Nat.le_refl _) _ l h]
  have a : i.toNat<dest (apply c q) := by have := range (apply c q);omega
  have f := sample (apply c q) 171052 _ a
  change ray (tape (ref (apply c q))) rest (↑i.toNat)=_ at f
  simpa [Int.toNat_of_nonneg (by omega : 0≤i)] using f

theorem window (s : loaded x q) (p : receives x c) : Valid (ray x 32) (apply c q) 0 :=
  ⟨fun t _ h => follow s p t h _ (by decide) (by decide),
    fun t _ h => follow s p t h _ (by decide) (by decide)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
