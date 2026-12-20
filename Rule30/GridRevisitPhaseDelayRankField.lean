import Rule30.GridRevisitPhaseDelayRank

/-! One fixed western field supplies infinitely many control rounds. -/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
open HiddenFollow HiddenFollow.Phase
open Tally (Section Placed)
open Ruler (frame)

def bank (p k : Nat) : Bool :=
  Tally.patch (fun _ => false) 0 ((p+90*(k/12354))%34) (Wander.code cycle)
    (-1-↑(k%12354:Nat))
def field : Row :=
  Tally.patch (fun i => bank 48 (-2521-i).toNat) (-132) 22 (Wander.code warmup)

theorem scroll (p k : Nat) : bank p (k+12354)=bank (p+90) k := by
  rw [bank,bank,show (k+12354)/12354=k/12354+1 by omega,
    show p+90*(k/12354+1)=p+90+90*(k/12354) by omega,show (k+12354)%12354=k%12354 by omega]

theorem period (p k : Nat) : bank p (k+210018)=bank p k := by
  rw [bank,bank,show (k+210018)%12354=k%12354 by omega,
    show (p+90*((k+210018)/12354))%34=(p+90*(k/12354))%34 by omega]

variable {x y : Row} {p q : Nat} {j k : Int} {u v : List Section}

theorem finite (h : Placed x j p v) (g : p%34=q%34)
    (e : ∀i : Int,j-↑(Tally.width v)≤i → i<j → x i=y (i+k)) :
    Placed y (j+k) q v := by
  induction v generalizing j p q with
  | nil => trivial
  | cons a v ih =>
    rw [Placed] at h ⊢
    rw [show j+k-↑a.size=j-↑a.size+k by omega]
    have eq (i : Int) (l : j-↑a.size-↑(Tally.width v)≤i) (b : i<j) : x i=y (i+k) := by
      apply e i _ b
      rw [Tally.width]
      omega
    refine ⟨?_,ih h.2 (by omega) (fun i l b => eq i l (by omega))⟩
    intro i l
    rw [show j+k-↑a.size+↑i=j-↑a.size+↑i+k by omega,←eq _ (by omega) (by omega)]
    exact h.1.rephase g _ l

theorem combine (h : Placed x j p u)
    (a : Placed x (j-↑(Tally.width u)) (p+Tally.shift u) v) :
    Placed x j p (u++v) := by
  induction u generalizing j p with
  | nil => simpa [Tally.width,Tally.shift] using a
  | cons b u ih =>
    rw [Tally.width,Tally.shift,show j-↑(b.size+Tally.width u)=j-↑b.size-↑(Tally.width u) by omega,
      ←Nat.add_assoc] at a
    rw [List.cons_append]
    exact ⟨h.1,ih h.2 a⟩

theorem supply (h : ∀i,i<j → x i=bank p (j-1-i).toNat) (n : Nat) :
    Placed x j p (Wander.code (line n)) := by
  induction n generalizing j p with
  | zero => trivial
  | succ n ih =>
    rw [line,(Wander.algebra true cycle (line n)).2.2.2.2.1]
    have a : Placed x j p (Wander.code cycle) := by
      have b := Tally.installed (fun _ => false) 0 (p%34) (Wander.code cycle)
      rw [←Int.zero_add j]
      apply finite b (by omega)
      intro i l u
      rw [show Tally.width (Wander.code cycle)=12354 by rfl] at l
      rw [h _ (by omega),bank,show (j-1-(i+j)).toNat/12354=0 by omega,
        show (-1:Int)-↑((j-1-(i+j)).toNat%12354:Nat)=i by omega,Nat.mul_zero,Nat.add_zero]
    apply combine a
    rw [show Tally.width (Wander.code cycle)=12354 by rfl,
      show Tally.shift (Wander.code cycle)=90 by rfl]
    apply ih
    intro i l
    rw [h _ (by omega),show (j-1-i).toNat=(j-↑(12354:Nat)-1-i).toNat+12354 by omega,scroll]

theorem laid (h : ∀i,i< -132 → x i=field i) (n : Nat) :
    Placed x (-132) 22 (Wander.code (work n)++[.sample]) := by
  have f : Placed x (-132) 22 (Wander.code warmup) :=
    (Tally.installed _ _ _ _).congr (fun i l => (h i l).symm)
  have g : Placed x (-2520) 48 (Wander.code (line (n+1))) := by
    apply supply
    intro i l
    rw [h _ (by omega),field,Tally.untouched _ _ _ _ _ (.inl
      (by rw [show Tally.width (Wander.code warmup)=2388 by rfl];omega))]
    rfl
  rw [append,(Wander.algebra true (line n) (line 1)).2.2.2.2.1] at g
  rw [work,(Wander.algebra true warmup (line n)).2.2.2.2.1,List.append_assoc]
  apply combine f
  have a : Wander.code (line 1)=[.sample]++[.sample,.sample,.panel .invert,.sample,.panel .hold] :=
    rfl
  rw [a,←List.append_assoc] at g
  exact Wander.take g

theorem left (i : Int) (l : i< -2520) : field i=bank 48 (-2521-i).toNat := by
  rw [field,Tally.untouched _ _ _ _ _ (.inl
    (by rw [show Tally.width (Wander.code warmup)=2388 by rfl];omega))]

end Rule30.Grid.Revisit.PhaseCounter.Delay.Rate.Rank
