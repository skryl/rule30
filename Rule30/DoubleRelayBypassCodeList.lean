import Rule30.DoubleRelayBypassCodeRun

/-!
In the entire interval from the initial shared test through the
common return to k the list contains 1+2n plus the number of
nonmatching symbols. The two choices single out complementary
subsets of the blocks.
-/
namespace Rule30.Two.RelayBypass.Code
open RelayBits (Prefix parity)

def inside (k : Nat) (b e : Bool) :=
  if e && b then [middle k] else
  if !e && !b then [front b k] else [front b k,middle k]

def heights (k : Nat) (e : Bool) : List Bool → List Nat
  | [] => [k]
  | b::xs =>
    let u := encode k xs
    block b u::(inside u b e ++ heights k e xs)

def times (k : Nat) (xs : List Bool) (e : Bool) :=
  (heights k e xs).map (delay (encode k xs))

variable {k d w m t : Nat} {e b : Bool}

theorem length (k : Nat) (xs : List Bool) (e : Bool) :
    (times k xs e).length=1+2*xs.length+xs.count (!e) := by
  rw [times,List.length_map]
  induction xs with
  | nil => simp [heights]
  | cons b xs ih =>
    rw [heights,List.length_cons,List.length_append,ih,List.length_cons,List.count_cons]
    cases b <;> cases e <;> simp [inside] <;> omega

theorem interior (w k : Nat) (b e : Bool) :
    w∈inside k b e ↔
      (w=front b k ∧ (e && b)=false) ∨ (w=middle k ∧ (!e && !b)=false) := by
  cases b <;> cases e <;> simp [inside]

theorem extend (b : Bool) (p : Prefix k w) : Prefix (block b k) w := by
  obtain ⟨r,s,t⟩ := halves k b
  apply Prefix.deeper;rw [r];apply Prefix.deeper;rw [s];apply Prefix.deeper;rw [t];exact p

theorem marks (h : 0<k) (r : Entry d (block b k)) (e : Bool) :
    let u := parity d ^^ e
    selected d (block b k) u=true ∧
    selected d (front b k) u=(!(e && b)) ∧
    selected d (middle k) u=(!(!e && !b)) := by
  obtain ⟨_,j,_,s,t⟩ := path h r
  dsimp only [selected]
  rw [r.flag,Bool.false_and,j,s,t.same,(signs h b).2.1,(signs h b).2.2]
  cases e <;> cases b <;> cases parity k <;> decide

theorem contains (p : 0<k) (xs : List Bool) (r : Entry d (encode k xs)) (e : Bool) (w : Nat) :
    w∈heights k e xs ↔
      Prefix (encode k xs) w ∧ k≤w ∧ selected d w (parity d ^^ e)=true := by
  induction xs with
  | nil =>
    rw [encode] at r
    rw [heights,encode,List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨.first p,by omega,by rw [selected,r.flag];simp⟩
    rintro ⟨q,h,_⟩;have := q.bounds;omega
  | cons b xs ih =>
    rw [encode] at r
    obtain ⟨a,i,c,s,f⟩ := path (positive p xs) r
    obtain ⟨x,y,z⟩ := marks (positive p xs) r e
    rw [heights,List.mem_cons,List.mem_append,interior,ih f,encode]
    obtain ⟨l,n,o⟩ := order (encode k xs) b
    have u := size k xs
    obtain ⟨q,j,w1,v,_⟩ := path (positive p xs) (first (d:=block b (encode k xs)) (by omega))
    constructor
    · rintro (rfl|((⟨rfl,a⟩|⟨rfl,a⟩)|⟨g,t,v⟩))
      · exact ⟨.first (by omega),by omega,x⟩
      · exact ⟨q,by omega,by rw [y,a];rfl⟩
      · exact ⟨w1,by omega,by rw [z,a];rfl⟩
      exact ⟨extend b g,t,v⟩
    rintro ⟨g,t,v⟩
    rcases choices _ _ g with rfl|rfl|rfl|g
    · exact .inl rfl
    · rw [y] at v;exact .inr (.inl (.inl ⟨rfl,(Bool.not_eq_true' _).mp v⟩))
    · rw [z] at v;exact .inr (.inl (.inr ⟨rfl,(Bool.not_eq_true' _).mp v⟩))
    exact .inr (.inr ⟨g,t,v⟩)

theorem range (p : 0<k) (xs : List Bool) (e : Bool) (q : w∈heights k e xs) :
    k≤w ∧ w≤encode k xs := by
  obtain ⟨a,l,_⟩ := (contains p xs (first (positive p xs)) e w).mp q
  exact ⟨l,a.bounds.2⟩

theorem ordered (p : 0<k) (xs : List Bool) (e : Bool) :
    (heights k e xs).Pairwise (· > ·) := by
  induction xs with
  | nil => simp [heights]
  | cons b xs ih =>
    obtain ⟨l,n,o⟩ := order (encode k xs) b
    rw [heights,List.pairwise_cons,List.pairwise_append]
    refine ⟨?_,?_,ih,?_⟩
    · intro w h
      rw [List.mem_append,interior] at h
      rcases h with (⟨rfl,_⟩|⟨rfl,_⟩)|h
      · exact o
      · omega
      have := range p xs e h;omega
    · unfold inside;split
      · simp
      split <;> simp [n]
    intro i a j b
    have := range p xs e b
    rcases (interior _ _ _ _).mp a with ⟨rfl,_⟩|⟨rfl,_⟩ <;> omega

theorem timeline (p : 0<k) (xs : List Bool) (e : Bool) :
    (times k xs e).Pairwise (· < ·) := by
  rw [times,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (ordered p xs e)
  intro i j a b h
  have := range p xs e a
  unfold delay;omega

theorem included (p : 0<k) (xs : List Bool) (e : Bool) (q : t∈times k xs e) :
    t≤delay (encode k xs) k := by
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp q
  have := range p xs e l
  unfold delay;omega

theorem complete (p : 0<k) (xs : List Bool) (e : Bool) (h : Fits (encode k xs) m)
    (l : t≤delay (encode k xs) k) :
    (∃ q, Seed.current (run (board (encode k xs) e) t) m=some q ∧ q.pc=.branch) ↔
      t∈times k xs e := by
  have v := positive p xs
  have s := size k xs
  have u : t≤1040*(2*encode k xs)+4 := by unfold delay at l;omega
  simp only [board,Seed.launch _ _ v,Seed.exact _ v _ u h]
  have cond := condition (n:=2*encode k xs-(t+4)/1040) (t:=(t+4)%1040)
    (by omega) v (parity (encode k xs) ^^ e)
  dsimp only at cond
  rw [cond,times,List.mem_map]
  unfold delay at l
  constructor
  · rintro ⟨a,w,q,r,i⟩
    exact ⟨w,(contains p xs (first v) e w).mpr ⟨q,by omega,i⟩,by unfold delay;omega⟩
  rintro ⟨w,q,rfl⟩
  have := range p xs e q
  obtain ⟨f,g,r⟩ := (contains p xs (first v) e w).mp q
  exact ⟨by unfold delay;omega,w,f,by unfold delay;omega,r⟩

theorem count (p : 0<k) (xs : List Bool) (e : Bool) (h : Fits (encode k xs) m) :
    let ts := times k xs e
    let d := encode k xs
    ts.Pairwise (· < ·) ∧ ts.length=1+2*xs.length+xs.count (!e) ∧
    (∀ t∈ts, t≤delay d k) ∧
    (∀ t, t≤delay d k →
      ((∃ q, Seed.current (run (board d e) t) m=some q ∧ q.pc=.branch) ↔ t∈ts)) :=
  ⟨timeline p xs e,length k xs e,fun _ => included p xs e,fun _ => complete p xs e h⟩

/-- Relative to the start of the block both possible symbols
put their equality bit at the same time and the same displacement. -/
theorem wire (p : 0<k) (xs ys : List Bool) (b e : Bool)
    (h : Fits (encode k (xs++b::ys)) m) (i : Int) (hi : i=0 ∨ i=2) :
    let d := encode k (xs++b::ys)
    let u := encode k ys
    let v := block b u
    let z := run (board d e) (delay d v)
    let j := Choice.center (2*v) (RelayRuler.padding 0 d)+72
    run z (2080*(4*u+3)) (j-960*(4*(u:Int)+3)+i)=(e == b) := by
  have a := (letter p xs ys b e h).2.1.wires
  have l := (enters p xs (b::ys)).pre.bounds.2
  rw [encode] at l
  dsimp only at a ⊢
  generalize encode k (xs++b::ys)=d at a l ⊢
  generalize encode k ys=u at a l ⊢
  have q : block b u-front b u=4*u+3 := by unfold block front;split <;> omega
  rw [← run_add,show delay d (block b u)+2080*(4*u+3)=delay d (front b u) by unfold delay;omega]
  have r : Choice.center (2*block b u) (RelayRuler.padding 0 d)-960*(4*(u:Int)+3)=
      Choice.center (2*front b u) (RelayRuler.padding 0 d) := by
    unfold Choice.center Choice.distance;omega
  rw [show Choice.center (2*block b u) (RelayRuler.padding 0 d)+72-960*(4*(u:Int)+3)=
      Choice.center (2*front b u) (RelayRuler.padding 0 d)+72 by omega]
  rcases hi with rfl|rfl
  · exact a.1
  rw [Int.add_assoc]
  exact a.2

end Rule30.Two.RelayBypass.Code
