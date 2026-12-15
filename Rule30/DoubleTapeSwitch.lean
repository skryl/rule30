import Rule30.DoubleTape

/-! Interaction between the two independently loaded countdowns.
B's zero controls a write on the lowest bit of C. Every higher tap
agrees with the ordinary phase-shifted carry register at that tick. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape
open Ruler

variable {x y : Row} {o : Int} {b : Nat}

private theorem edgePhase (q : Rightmost (shift y o) (stock 820) (-1)) (t : Nat) :
    frame y t (o-1)=(!stock (820+t) (-1)) ∧ frame y t o=stock (820+t) 0 := by
  have h := Ruler.front q t
  rw [move,phase] at h
  have u := h.1
  have v := h.2 0 (by decide)
  rw [shift,show (-1:Int)+o=o-1 by omega] at u
  rw [shift,Int.zero_add] at v
  exact ⟨(show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ u,v⟩

private theorem floor (h : Incoming x o b)
    (q : Rightmost (shift y o) (stock 820) (-1)) (e : ∀ j<o, x j=y j)
    (j : Int) (lo : j≤o) : frame x 1870 j=frame y 1870 j := by
  have early (k : Int) (lt : k≤o) : frame x 1869 k=frame y 1869 k := by
    by_cases eq : k=o
    · subst k
      have p := (h.driver 1869 (by omega)).2
      rw [move,shift,Int.zero_add] at p
      exact p.trans (edgePhase q _).2.symm
    exact h.sameLower q e _ (by omega) _ (by omega)
  by_cases eq : j=o
  · subst j
    rw [(edgePhase q _).2,frame,show o+↑(1870:Nat)=o+1870 by omega,h.write.2.1]
    decide
  by_cases eq' : j=o-1
  · subst j
    rw [(edgePhase q _).1,frame,show o-1+↑(1870:Nat)=o+1869 by omega,h.write.1]
    decide
  rw [show (1870:Nat)=1869+1 by decide,add,add,tick,tick,early _ (by omega),
    early _ (by omega),early _ (by omega)]

private theorem checkpointIncoming (h : Incoming x o b) (i : Nat) (hi : i≤b) :
    Incoming (frame x (2020*i)) o (b-i) := by
  obtain ⟨z,u,v⟩ := h.step i hi
  refine ⟨z,?_,v⟩
  have eq : shift (frame x (2020*i)) o=shift (run x (2020*i)) (o+2020*i) := by
    funext j
    rw [shift,frame,shift]
    congr 1
    omega
  rwa [eq]

/-- No other lower tap has yet received the effect of the zero. -/
theorem Incoming.belowWrite (h : Incoming x o b)
    (q : Rightmost (shift y o) (stock 820) (-1)) (e : ∀ j<o, x j=y j)
    (i : Nat) (hi : i≤b) (j : Int) (lo : j<o-5) :
    frame x (2020*i+1873) j=frame y (2020*i+1873) j := by
  have u := Ruler.front q (2020*i)
  rw [move,phase,show stock (820+2020*i)=stock 820 by
    funext r;unfold stock;exact bit.same (by omega)] at u
  have f := floor (checkpointIncoming h i hi) u (h.sameLower q e _ (by omega))
  rw [add,add,show (1873:Nat)=1870+3 by decide,add _ 1870,add _ 1870]
  exact light_cone (fun k _ high => f k (by omega))

private theorem split (w a n b c : Nat) (p s d : Bool)
    (j : Int) (lo : lower w n≤j) :
    unlimited (triple w a n b c p s d) (dock w) j =
      frame (stream w w p s) (2020*delay n c) j := by
  by_cases hi : j<dock w
  · simp only [unlimited,if_pos hi,triple,stack,
      if_neg (by omega : ¬j<lower w n-5),if_neg (by omega : ¬j<lower w n)]
    change (if j<dock w then _ else _) = _
    rw [if_pos hi]
  rw [stream,unlimited.right _ _ _ j (by omega),unlimited,unlimited,
    if_neg hi,if_neg hi]

private theorem agrees (w a n b c : Nat) (p s d : Bool)
    (room : a+9*2^n+9≤w) (lt : c<2^n) (i : Nat) (hi : i≤b)
    (j : Int) (lo : lower w n≤j) (upper : j<dock w) (t : Nat)
    (valid : t=0 ∨ (t=1873 ∧ j<dock w-5)) :
    frame (triple w a n b c p s d) (2020*i+t) j =
      frame (stream w w p s) (2020*(delay n c+i)+t) j := by
  let x := triple w a n b c p s d
  have h := (triple.start w a n b c p s d room lt).1.right
  have q := DoubleTape.upper h.command (by unfold dock;omega)
  have e (r : Int) (hr : r<dock w) : x r=unlimited x (dock w) r := (if_pos hr).symm
  have f : frame x (2020*i+t) j=frame (unlimited x (dock w)) (2020*i+t) j := by
    rcases valid with z|⟨z,v⟩
    · exact h.sameLower q e _ (by omega) _ upper
    subst t
    exact h.belowWrite q e i hi j v
  apply f.trans
  rw [Ruler.same (split w a n b c p s d) _ j lo,Nat.mul_add,Nat.add_assoc,
    add (stream w w p s)]


private theorem tracked (w a n b c : Nat) (p s d : Bool)
    (room : a+9*2^n+9≤w) (lt : c<2^n) (i : Nat) (hi : i≤b) :
    Store (run (triple w a n b c p s d) (2020*i)) (dock w+2020*i)
      p (s ^^ decide ((delay n c+i)%2=1)) := by
  have g (j : Int) (lo : 2≤j) (hi' : j≤5) :
      run (triple w a n b c p s d) (2020*i) (dock w+2020*i-j) =
      run (stream w w p s) (2020*(delay n c+i))
        (dock w+2020*↑(delay n c+i:Nat)-j) := by
    have e := agrees w a n b c p s d room lt i hi (dock w-j)
      (by unfold lower dock leftCell;omega) (by omega) 0 (.inl rfl)
    rw [Nat.add_zero,Nat.add_zero,frame,frame,
      show dock w-j+↑(2020*i:Nat)=dock w+2020*i-j by omega,
      show dock w-j+↑(2020*(delay n c+i):Nat)=dock w+2020*↑(delay n c+i:Nat)-j by omega] at e
    exact e
  unfold Store
  rw [g 5 (by decide) (by decide),g 4 (by decide) (by decide),
    g 3 (by decide) (by decide),g 2 (by decide) (by decide)]
  exact (running w w (by omega) p s _).2.1

private theorem firstWrite (w a n b c : Nat) (p s d : Bool)
    (room : a+9*2^n+9≤w) (lt : c<2^n) (i : Nat) (hi : i≤b) :
    let x := triple w a n b c p s d
    let j := dock w+2020*i
    let flag := run x (2020*i+1871) (j+1870)
    flag=decide (i=b) ∧
    run x (2020*i+1873) (j+1868)=(s ^^ decide ((delay n c+i)%2=1) ^^ p ^^ flag) := by
  have h := (triple.start w a n b c p s d room lt).1.right.step i hi
  have f := (tracked w a n b c p s d room lt i hi).read h
  dsimp only
  rw [run_add _ _ 1871,run_add _ _ 1873,h.write.2.2.2]
  exact ⟨decide_eq_decide.mpr (by omega),f.2.2.2⟩

/-- On an ordinary n-bit countdown with n positive, the input to
the B-controlled write is exactly the parity of the independent
remaining C. The two operands and the result are raw physical bits. -/
theorem cross (w a n b c : Nat) (d : Bool) (pos : 0<n)
    (room : a+9*2^n+9≤w) (lt : c<2^n) (i : Nat) (hi : i≤b) (lo : i≤c) :
    let x := triple w a n b c false false d
    let j := dock w+2020*i
    let t := 2020*i
    run x t (j-5)=decide ((c-i)%2=1) ∧
    run x (t+1871) (j+1870)=decide (i=b) ∧
    run x (t+1873) (j+1868)=(run x t (j-5) ^^ run x (t+1871) (j+1870)) := by
  have h := tracked w a n b c false false d room lt i hi
  obtain ⟨u,v⟩ := firstWrite w a n b c false false d room lt i hi
  have even : 2^n%2=0 := by
    obtain ⟨m,em⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    rw [em,Nat.pow_succ,Nat.mul_mod_left]
  have value : (delay n c+i)%2=(c-i)%2 := by unfold delay;omega
  dsimp only
  rw [h.1,v,value,Bool.false_xor,Bool.xor_false]
  exact ⟨rfl,u,rfl⟩

/-- At +1873 the first tap is switched exactly by B's physical
zero report. Every other tap still matches the reference register
at the same observation phase. -/
theorem switch (w a n : Nat) (p s : Bool) (room : a+9*2^n+9≤w) :
    let z := stream w w p s
    ∃ r, Transit.Front.Rays z 2020 r ∧ r 0=dock w-5 ∧
      ∀ b c : Nat, c<2^n → ∀ (d : Bool) (i : Nat), i≤b →
        let x := triple w a n b c p s d
        let flag := run x (2020*i+1871) (dock w+2020*i+1870)
        flag=decide (i=b) ∧
        ∀ k<n, frame x (2020*i+1873) (r k) =
          (frame z (2020*(delay n c+i)+1873) (r k) ^^ (flag && decide (k=0))) := by
  obtain ⟨r,v,f,lim,_⟩ := binary w w (by omega) p s
  refine ⟨r,v,f,?_⟩
  intro b c lt d i hi
  obtain ⟨u,q⟩ := firstWrite w a n b c p s d room lt i hi
  refine ⟨u,?_⟩
  intro k hk
  by_cases zero : k=0
  · subst k
    rw [f,frame,frame,show dock w-5+↑(2020*i+1873:Nat)=dock w+2020*i+1868 by omega,
      show dock w-5+↑(2020*(delay n c+i)+1873:Nat)=
        dock w+2020*↑(delay n c+i:Nat)+1868 by omega,q,
      (running w w (by omega) p s (delay n c+i)).2.2,decide_eq_true rfl,Bool.and_true]
  have h := v.earlier (show 0<k by omega)
  have pwr := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt hk)
  have low := (lim k).1
  have guard : lower w n≤r k := by
    unfold lower
    have e := Int.ofNat_le.mpr pwr
    omega
  rw [decide_eq_false zero,Bool.and_false,Bool.xor_false]
  exact agrees w a n b c p s d room lt i hi _ guard (lim k).2 _ (.inr ⟨rfl,by omega⟩)


/-- A descending counter which rolls over after zero. -/
def counter (n c i : Nat) := (2^n-((delay n c+i)%2^n))%2^n

theorem counter.start (n c : Nat) (lt : c<2^n) : counter n c 0=c := by
  rw [counter,Nat.add_zero,delay]
  by_cases zero : c=0
  · simp [zero]
  rw [Nat.mod_eq_of_lt (by omega : 2^n-c<2^n),Nat.sub_sub_self (by omega),
    Nat.mod_eq_of_lt lt]

private theorem negative (m u : Nat) (lt : u<m) :
    (m-u)%m=if u=0 then 0 else m-u := by
  split
  next e => simp [e]
  exact Nat.mod_eq_of_lt (by omega)

theorem counter.next (n c i : Nat) (pos : 0<n) :
    counter n c (i+1)=if counter n c i=0 then 2^n-1 else counter n c i-1 := by
  have hi : 1<2^n := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤n by omega)
  let u := (delay n c+i)%2^n
  have lt : u<2^n := Nat.mod_lt _ (by omega)
  have e : (delay n c+(i+1))%2^n=(u+1)%2^n := by
    unfold u
    rw [←Nat.add_assoc,Nat.mod_add_mod]
  unfold counter
  rw [e,negative _ _ lt,negative _ _ (Nat.mod_lt _ (by omega))]
  change (if (u+1)%2^n=0 then 0 else 2^n-(u+1)%2^n)=
    if (if u=0 then 0 else 2^n-u)=0 then 2^n-1 else (if u=0 then 0 else 2^n-u)-1
  by_cases full : u+1=2^n
  · rw [full,Nat.mod_self]
    simp [show u≠0 by omega,show 2^n-u≠0 by omega]
    omega
  rw [Nat.mod_eq_of_lt (by omega : u+1<2^n)]
  by_cases eq : u=0
  · simp [eq]
  simp only [if_neg (by omega : u+1≠0),if_neg eq,if_neg (by omega : 2^n-u≠0)]
  omega

theorem counter.parity (n c i : Nat) (pos : 0<n) :
    counter n c i%2=(delay n c+i)%2 := by
  have divides : 2∣2^n := by
    obtain ⟨m,e⟩ : ∃ m, n=m+1 := ⟨n-1,by omega⟩
    rw [e,Nat.pow_succ']
    exact Nat.dvd_mul_right _ _
  rw [counter,Nat.mod_mod_of_dvd _ divides]
  have rem := Nat.mod_mod_of_dvd (delay n c+i) divides
  have even := Nat.mod_eq_zero_of_dvd divides
  have low := Nat.mod_lt (delay n c+i) (Nat.two_pow_pos n)
  omega

/-- The binary countdown can roll over arbitrarily often before B
reaches zero. At any such checkpoint the current low bit of C is
the input to the write controlled by B. All higher taps agree with
their ordinary phase at the time of that write. -/
theorem rolling (w a n : Nat) (pos : 0<n) (room : a+9*2^n+9≤w) :
    let z := stream w w false false
    ∃ r, Transit.Front.Rays z 2020 r ∧ r 0=dock w-5 ∧
      ∀ b c : Nat, c<2^n → ∀ (d : Bool) (i : Nat), i≤b →
        let x := triple w a n b c false false d
        let t := 2020*i
        let j := dock w+2020*i
        let flag := run x (t+1871) (j+1870)
        remaining z r (digits x r i) n=counter n c i ∧
        run x t (j-5)=decide (counter n c i%2=1) ∧
        flag=decide (i=b) ∧
        run x (t+1873) (j+1868)=(run x t (j-5) ^^ flag) ∧
        ∀ k<n, frame x (t+1873) (r k) =
          (frame z (2020*(delay n c+i)+1873) (r k) ^^ (flag && decide (k=0))) := by
  obtain ⟨r,v,f,lim,_⟩ := binary w w (by omega) false false
  obtain ⟨r',v',_,action⟩ := switch w a n false false room
  have same : r'=r := by
    funext k
    exact (v' k).unique (v k)
  subst r'
  refine ⟨r,v,f,?_⟩
  intro b c lt d i hi
  have h := tracked w a n b c false false d room lt i hi
  obtain ⟨u,l⟩ := firstWrite w a n b c false false d room lt i hi
  refine ⟨?_,?_,u,?_,(action b c lt d i hi).2⟩
  · have e : Arithmetic.Agree n (digits (stream w w false false) r (delay n c+i))
        (digits (triple w a n b c false false d) r i) := by
      intro k hk
      have pwr := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt hk)
      have low := (lim k).1
      have guard : lower w n≤r k := by
        unfold lower
        have e := Int.ofNat_le.mpr pwr
        omega
      exact (agrees w a n b c false false d room lt i hi _ guard (lim k).2 0 (.inl rfl)).symm
    rw [remaining,decoded v e,counter]
  · rw [h.1,counter.parity n c i pos,Bool.false_xor]
  rw [l,h.1,Bool.xor_false]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape
