import Rule30.WatchFarCode

/-!
A retrospective exclusion of premature reports. If a later row
contains sufficiently many copies of the twelve-cell block starting
at site 1, then every earlier row was quiet at sites 0 and 1.
No restriction on the earlier computations is needed.
-/
namespace Rule30.Watched.Control.Twelve.Guard

def stock (t : Nat) : Row :=
  fun i => (3984:Nat).testBit ((i+4*↑t)%12).toNat

theorem forward (t : Nat) : step (stock t)=stock (t+1) := by
  funext i
  have a : ∀ j : Fin 12, localRule ((3984:Nat).testBit ((j.val+11)%12))
    ((3984:Nat).testBit j.val) ((3984:Nat).testBit ((j.val+1)%12)) =
    (3984:Nat).testBit ((j.val+4)%12) := by decide +kernel
  have z := a ⟨((i+4*↑t)%12).toNat,by omega⟩
  simp only at z
  rw [show (((i+4*↑t)%12).toNat+11)%12=((i-1+4*↑t)%12).toNat by omega,
      show (((i+4*↑t)%12).toNat+1)%12=((i+1+4*↑t)%12).toNat by omega,
      show (((i+4*↑t)%12).toNat+4)%12=((i+4*↑(t+1:Nat))%12).toNat by omega] at z
  exact z

private def pull (s : Row) (j : Int) : Rail := fun k => s (j-↑k)

private theorem inverse (s : Row) (j : Int) (k : Nat) :
    pairs (pull (step s) j) (s j,s (j+1)) k=(s (j-↑k),s (j-↑k+1)) := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    rw [pairs,ih,pull,step,push,show j-↑(k+1:Nat)=j-↑k-1 by omega,
      show j-↑k-1+1=j-↑k by omega]
    cases s (j-↑k-1) <;> cases s (j-↑k) <;> cases s (j-↑k+1) <;> rfl

private theorem congruent {p q : Rail} {m n : Nat} {u v : Pair}
    (le : m≤n) (base : pairs p u m=pairs q v m)
    (h : ∀ i<n,p i=q i) : pairs p u n=pairs q v n := by
  induction n with
  | zero => rw [show m=0 by omega] at base;exact base
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e] at base;exact base
    rw [pairs,pairs,h _ (by omega),ih (by omega) (fun i hi => h i (by omega))]

private def edge (t : Nat) : Int := 8*↑t+13
private def guide : Rail := fun i => (450:Nat).testBit i

private theorem forced (t : Nat) (p : Pair) :
    pairs (pull (stock (t+1)) (edge t)) p 9=(true,false) := by
  have m : ∀ k : Fin 9,(3984:Nat).testBit ((17-k.val)%12)=guide k.val := by
    decide +kernel
  have h (i : Nat) (hi : i<9) : pull (stock (t+1)) (edge t) i=guide i := by
    rw [pull,stock,edge,show ((8*↑t+13-↑i+4*↑(t+1:Nat):Int)%12).toNat=(17-i)%12 by omega]
    exact m ⟨_,hi⟩
  have a : pairs (pull (stock (t+1)) (edge t)) p 9=pairs guide p 9 :=
    congruent (m:=0) (by decide) rfl h
  rw [a]
  rcases p with ⟨b,c⟩
  cases b <;> cases c <;> decide +kernel

def band (s : Row) (t : Nat) :=
  ∀ i : Int, 1≤i → i≤8*↑t+5 → s i=stock t i

theorem back {s : Row} {t : Nat} (h : band (step s) (t+1)) :
    ∀ i : Int, 0≤i → i≤8*↑t+5 → s i=stock t i := by
  let j := edge t
  have z (i : Nat) (hi : i<8*t+13) :
      pull (step s) j i=pull (stock (t+1)) j i :=
    h _ (by unfold j edge;omega) (by unfold j edge;omega)
  have b (k : Nat) (l : 9≤k) (u : k≤8*t+13) :
      (s (j-↑k),s (j-↑k+1))=(stock t (j-↑k),stock t (j-↑k+1)) := by
    rw [←inverse,←inverse (stock t),forward]
    apply congruent l _ (fun i hi => z i (by omega))
    rw [congruent (m:=0) (n:=9) (p:=pull (step s) j) (u:=(s j,s (j+1))) (q:=pull (stock (t+1)) j) (v:=(s j,s (j+1)))
      (by decide) rfl (fun i hi => z i (by omega))]
    unfold j
    rw [forced,forced]
  intro i lo hi
  by_cases e : i=8*↑t+5
  · have a := congrArg Prod.snd (b 9 (by decide) (by omega))
    simp only [show j-↑(9:Nat)+1=i by unfold j edge;omega] at a
    exact a
  have a := congrArg Prod.fst (b (j-i).toNat (by unfold j edge;omega) (by unfold j edge;omega))
  simp only [show j-↑(j-i).toNat=i by unfold j edge;omega] at a
  exact a

theorem quietAt {s : Row} {n t : Nat} (le : n≤t) (h : band (run s n) t) :
    Gap s n (run s n) := by
  refine ⟨rfl,?_⟩
  induction n generalizing t with
  | zero => intro j hj;omega
  | succ n ih =>
    obtain ⟨t,rfl⟩ : ∃ u,t=u+1 := ⟨t-1,by omega⟩
    have a := back (s:=run s n) h
    intro j hj
    by_cases e : j=n
    · subst j
      rw [alarm_iff,a 0 (by decide) (by omega),a 1 (by decide) (by omega),stock,stock]
      rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with z|z|z
      · rw [show (0+4*↑t:Int)%12=0 by omega,show (1+4*↑t:Int)%12=1 by omega];decide
      · rw [show (0+4*↑t:Int)%12=4 by omega];intro v;exact Bool.false_ne_true v.1.symm
      rw [show (0+4*↑t:Int)%12=8 by omega];intro v;exact Bool.false_ne_true v.1.symm
    exact ih (t:=t) (by omega) (fun i lo hi => a i (by omega) hi) j (by omega)

theorem quiet {s : Row} {t : Nat} (h : band (run s t) t) : Gap s t (run s t) :=
  quietAt (Nat.le_refl _) h

theorem blocks {s : Row} {t d x : Nat} {p : Rail}
    (m : t%3=0) (width : 8*t+5≤12*d) (h : s=build p (pack d x)) : band s t := by
  intro i lo hi
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  have a : Match (pack d x >>> (12*(j/12))) 1992 12 :=
    Match.same (count d x (by omega))
  have b := a (j%12) (by omega)
  rw [Nat.testBit_shiftRight,show 12*(j/12)+j%12=j by omega] at b
  have k : ∀ z : Fin 12,(1992:Nat).testBit z.val=(3984:Nat).testBit ((1+z.val)%12) :=
    by decide +kernel
  rw [h,Control.right,b,stock,show ((1+↑j+4*↑t:Int)%12).toNat=(1+j%12)%12 by omega]
  exact k ⟨_,by omega⟩

theorem landing {s : Row} {t d x : Nat} {p : Rail}
    (m : t%3=0) (width : 8*t+5≤12*d)
    (h : run s t=build p (pack d x)) : Gap s t (build p (pack d x)) :=
  ⟨h,(quiet (blocks m width h)).silent⟩

theorem buffered {s : Row} {t d x : Nat} {p : Rail}
    (width : 8*t+21≤12*d) (h : run s t=build p (pack d x)) : Gap s t (build p (pack d x)) :=
  ⟨h,(quietAt (t:=3*((t+2)/3)) (n:=t) (by omega) (blocks (by omega) (by omega) h)).silent⟩

end Rule30.Watched.Control.Twelve.Guard
