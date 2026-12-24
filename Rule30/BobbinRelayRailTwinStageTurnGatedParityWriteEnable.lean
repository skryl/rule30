import Rule30.BobbinRelayRailTwinStageTurnGatedParityWriteAction

/-!
The first low selects a common write date for every launch sharing a given lower prefix.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {m r s d q : Nat}

theorem shortSteps (l : q<tap m) (d r : Nat) :
    steps (cycle (r%2^m)) d q=steps (cycle r) d q := by
  have e (i n : Nat) : steps (cycle (i+2^m*n)) d q=steps (cycle i) d q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (((pair m (i+2^m*n)).steps d).same q l).trans ih
  have v := e (r%2^m) (r/2^m)
  rw [Nat.mod_add_div] at v
  exact v.symm

theorem shortLayer (h : Live x r) (k : Live y s)
    (l : q<tap m) (t : 2*(38+d)≤q) (g : r%2^m=s%2^m) :
    layer x (after r+d) q=layer y (after s+d) q := by
  rw [live h t,live k t,←shortSteps l _ r,←shortSteps l _ s,g]

theorem sameBit (h : Live x r) (k : Live y s) (l : 1≤m)
    (t : d≤length (tap m)) (g : r%2^m=s%2^m) :
    layer x (after r+d) (tap m)=layer y (after s+d) (tap m) ↔
      r%2^(m+1)=s%2^(m+1) := by
  have z := safe _ (deep l)
  constructor
  · intro e
    exact Decidable.byContradiction fun p =>
      (delay h k ⟨g,p⟩ l d (by omega)).1 e
  exact shortLayer h k (rising m) (by omega)

theorem earliest (f : Nat → Bool) (n : Nat) (h : ∃i≤n,f i=false) :
    ∃d≤n,f d=false ∧ ∀i<d,f i=true := by
  induction n with
  | zero =>
    obtain ⟨i,a,b⟩ := h
    exact ⟨i,a,b,by intro j l;omega⟩
  | succ n ih =>
    by_cases w : ∃i≤n,f i=false
    · obtain ⟨d,u,v,s⟩ := ih w
      exact ⟨d,by omega,v,s⟩
    obtain ⟨i,a,b⟩ := h
    refine ⟨i,a,b,?_⟩
    intro j l
    cases e : f j with
    | true => rfl
    | false => exact False.elim (w ⟨j,by omega,e⟩)

/-- Wait for the *other* input to be low. At that tick the raw control
alone supplies the toggle. No comparison with another execution is needed. -/
def Enabled (x : Row) (a d q : Nat) :=
  (∀i<d,layer x (a+i) (q-1)=true) ∧
  layer x (a+d) (q-1)=false ∧
  layer x (a+d+1) (q+1)=(layer x (a+d) (q+1) ^^ layer x (a+d) q)

theorem shared (h : Live x r) (l : 1≤m) :
    ∃d≤length (tap m),∀y s,Live y s → r%2^m=s%2^m →
      Enabled y (after s) d (tap m) ∧
      (layer x (after r+d) (tap m)=layer y (after s+d) (tap m) ↔
       r%2^(m+1)=s%2^(m+1)) := by
  have p := deep l
  have z := safe _ p
  have u : layer x (after r) 116=steps (cycle r) 38 116 := live h (t:=0) (by decide)
  have v : layer x (after r) 117=steps (cycle r) 38 117 := live h (t:=0) (by decide)
  have o := opening p (x:=x) (t:=after r) (by rw [u,v];exact low r)
  obtain ⟨d,w,b,c⟩ := earliest (fun t => layer x (after r+t) (tap m-1)) _ o
  refine ⟨d,w,?_⟩
  intro y s k g
  have eq (i : Nat) (a : i≤d) :=
    shortLayer h k (q:=tap m-1) (d:=i) (by omega) (by omega) g
  have e := (eq d (Nat.le_refl _)).symm.trans b
  refine ⟨⟨fun i a => (eq i (by omega)).symm.trans (c i a),e,?_⟩,sameBit h k l w g⟩
  rw [lower (by omega),e,Bool.or_false]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Contrast
