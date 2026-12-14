import Rule30.QuickLive

/-!
All sixteen truth tables select between two ongoing detector streams.
The two data cells are fixed across all layouts and the remaining
suffix is free. The rejected stream is silent even during startup.
-/
namespace Rule30.Quick.Route.Decision

def value (g : Fin 16) (a b : Bool) := g.val.testBit (a.toNat+2*b.toNat)

def base (g : Fin 16) : Nat :=
  match g.val with
  | 0 => 2713     | 1 => 1119906  | 2 => 3971737  | 3 => 4167321
  | 4 => 1967081  | 5 => 2165353  | 6 => 4232505  | 7 => 4724025
  | 8 => 1183209  | 9 => 15931042 | 10 => 232937  | 11 => 8755251
  | 12 => 597161  | 13 => 2364729 | 14 => 496953  | _ => 1

def layout (g : Fin 16) (a b : Bool) :=
  (base g <<< 1) ||| put 14 a ||| put 15 b

def input (g : Fin 16) (a b : Bool) (u : Nat) := layout g a b ||| (u <<< 77)

def initial (g : Fin 16) (a b : Bool) (u : Nat) := Watched.state 0 (input g a b u)

def memory (g : Fin 16) (a b : Bool) (u : Nat) :=
  memoryAt (input g a b u) (value g a b) 57

private theorem bit (j k : Nat) (b : Bool) :
    (put j b).testBit k=(decide (k=j) && b) := by
  cases b <;> simp [put,Nat.testBit_two_pow,eq_comm]

private theorem holes : ∀ g : Fin 16, ((base g) <<< 1).testBit 14=false ∧
    ((base g) <<< 1).testBit 15=false := by decide +kernel

theorem apart (g : Fin 16) (a b : Bool) (u : Nat) (i : Int) :
    initial g a b u i =
      if i=15 then a else if i=16 then b else initial g false false u i := by
  by_cases h : i≤0
  · rw [initial,initial,Watched.left _ _ h,Watched.left _ _ h,
      if_neg (by omega),if_neg (by omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [initial,initial,Watched.right,Watched.right]
  have q : ∀ k, k<77 → (u <<< 77).testBit k=false := by
    intro k hk
    rw [Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬77≤k),Bool.false_and]
  by_cases first : j=14
  · subst j;simp [input,layout,Nat.testBit_or,bit,q 14 (by decide),(holes g).1]
  by_cases second : j=15
  · subst j;simp [input,layout,Nat.testBit_or,bit,q 15 (by decide),(holes g).2]
  simp [input,layout,Nat.testBit_or,bit,first,second,show 1+↑j≠(15:Int) by omega,
    show 1+↑j≠(16:Int) by omega]

private theorem range : ∀ g : Fin 16, ∀ a b : Bool,
    (layout g a b).testBit 0=false ∧ layout g a b<2^77 := by decide +kernel

def header (g : Fin 16) (a b : Bool) :=
  List.ofFn (fun i : Fin 76 => (layout g a b).testBit (i.val+1))

theorem encoded (g : Fin 16) (a b : Bool) (data : List Bool) :
    Watched.code.row (header g a b++data)=initial g a b (Watched.pack data) := by
  rw [Watched.encoded,Watched.row,initial]
  apply congrArg (Watched.state 0)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftLeft,input,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases j with
  | zero => rw [(range g a b).1];rfl
  | succ j =>
    rw [decide_eq_true (show j+1≥1 by omega),Bool.true_and,Nat.add_sub_cancel,
      Watched.pack_bit]
    by_cases h : j<76
    · rw [List.getElem?_append_left (by simp [header,h]),
        List.getElem?_eq_getElem (by simp [header,h]),
        decide_eq_false (by omega : ¬j+1≥77),Bool.false_and,Bool.or_false]
      simp only [header,List.getElem_ofFn];rfl
    rw [List.getElem?_append_right (by simp [header];omega),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (range g a b).2
        (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,
      decide_eq_true (show j+1≥77 by omega),Bool.true_and,Watched.pack_bit,
      show j+1-77=j-76 by omega]
    simp [header]

private def quiet (x : Nat) (v : Bool) (d : Nat) :=
  (decide (d%4≠0) || !x.testBit 0) &&
    !(((x >>> (fromSite v-1)) % (1 <<< (prior v+2))) == tag v)

private def clean (x : Nat) (v : Bool) : Nat → Bool
  | 0 => true
  | d+1 => clean x v d && quiet (sweep x d) v d

private theorem within (x k : Nat) (v : Bool) (p : clean x v k=true) (d : Nat) (hd : d<k) :
    (d%4=0 → (sweep x d).testBit 0=false) ∧ ¬Lit (sweep x d) v := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [clean,Bool.and_eq_true] at p
    by_cases e : d=k
    · subst k
      obtain ⟨_,h⟩ := p
      rw [quiet,Bool.and_eq_true,Bool.not_eq_true'] at h
      constructor
      · intro z
        simpa [z] using h.1
      intro l
      have q := h.2
      have width : tag v<2^(prior v+2) := by cases v <;> decide
      have eq : ((sweep x d >>> (fromSite v-1)) % (1 <<< (prior v+2)))=tag v := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
        by_cases a : i<prior v+2
        · rw [decide_eq_true a,Bool.true_and];exact l ⟨i,a⟩
        rw [decide_eq_false a,Bool.false_and,Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le width (Nat.pow_le_pow_right (by decide) (by omega)))]
      rw [eq] at q;simp at q
    exact ih p.1 (by omega)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem check : ∀ g : Fin 16, ∀ a b : Bool,
    let x := layout g a b
    let w := value g a b
    clean x (!w) 57=true ∧ Frame (sweep x 57) w ∧ Ready (sweep x 57 >>> spot w) := by
  decide +kernel

private theorem raw (g : Fin 16) (a b : Bool) : Warm (layout g a b) (value g a b) 57 :=
  ⟨fun i => within _ _ _ (check g a b).1 i.val i.isLt,(check g a b).2⟩

theorem warm (g : Fin 16) (a b : Bool) (u : Nat) : Warm (input g a b u) (value g a b) 57 :=
  Warm.transfer (raw g a b) (Agree.of_or _ _ _)

theorem mounted (g : Fin 16) (a b : Bool) (u : Nat) :
    Mounted (run (initial g a b u) 57) (value g a b) (memory g a b u) ∧
      Ready (memory g a b u) := ⟨(warm g a b u).mount (by decide),(warm g a b u).2.2⟩

theorem accepts (g : Fin 16) (a b : Bool) (u : Nat) (v : Bool) :
    (beacon v).eventually (initial g a b u) ↔ v=value g a b :=
  (warm g a b u).accepts (by decide) v

theorem ongoing (g : Fin 16) (a b : Bool) (u n : Nat) :
    let x := initial g a b u
    let v := value g a b
    (∃ i, n≤i ∧ i<n+17 ∧ transfer (word (memory g a b u) i)=true ∧
      (beacon v).fires (run x (57+(8*i+6)))) ∧
    (∃ i, n≤i ∧ i<n+9 ∧ ¬(beacon v).fires (run x (57+(8*i+6)))) :=
  (warm g a b u).ongoing (by decide) n

theorem recurring (g : Fin 16) (a b : Bool) (u : Nat) (v : Bool) :
    (∀ t : Nat, ∃ s≥t, (beacon v).fires (run (initial g a b u) s)) ↔ v=value g a b := by
  constructor
  · intro p
    obtain ⟨s,_,e⟩ := p 0
    exact (accepts _ _ _ _ _).mp ⟨s,e⟩
  intro p t
  rw [p]
  obtain ⟨i,h,_,_,e⟩ := (ongoing g a b u t).1
  exact ⟨_,by omega,e⟩

end Rule30.Quick.Route.Decision
