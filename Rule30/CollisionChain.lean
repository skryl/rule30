import Rule30.Collision

/-! A tape of independent switches. The first true pair emits a pulse,
which passes through every inactive pair to its left. No decision is made
outside the automaton. -/
namespace Rule30.Collision.Chain
open Rule30.Packet Plan.Packed Ruler

abbrev Pair := Bool × Bool

def on (p : Pair) : Bool := p.1 && p.2

def suffix := 0x3f1c43f1c43f1c407101c40710

def block (p : Pair) := patch p.1 p.2 ||| (suffix <<< 54)

def seam := 0xfc710f

def pad : Nat := 0xfc710

theorem restored (p q : Pair) : on p = false →
    agree 156 (evolve (join 1 156 (block p) (block q)) 12) (block p) = true := by
  rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩;decide +revert +kernel

theorem blankAfter : ∀ p : Pair, on p = false →
    agree 156 (evolve (join 1 156 (block p) CountRail.guard) 12) (block p) = true := by
  intro p;rcases p with ⟨a,b⟩;decide +revert +kernel

theorem preserves : ∀ p : Pair,
    agree 24 (evolve (join 1 24 seam (block p)) 12) seam = true := by
  intro p;rcases p with ⟨a,b⟩;decide +revert +kernel

theorem launches : ∀ p : Pair, on p = true →
    agree 16 (evolve (block p) 12) 0x8710 = true := by
  intro p;rcases p with ⟨a,b⟩;decide +revert +kernel

theorem transfers : ∀ p : Pair, on p = false →
    Weighted.verify seam 0x8710 196
      (join 1 24 seam (join 1 156 (block p) 0x8710)) 8 = true := by
  intro p;rcases p with ⟨a,b⟩;decide +revert +kernel

/-- The tape is listed starting next to the reader. -/
def Tape (x : Row) (j : Int) : List Pair → Prop
  | [] => ∀ i < j, x i = background (i-j)
  | p::w => Has x (j-156) 156 (block p) ∧ Tape x (j-156) w

variable {x : Row} {j : Int} {w : List Pair} {p : Pair}

theorem Tape.last (h : Tape x j w) : Has x (j-24) 24 seam := by
  cases w with
  | nil =>
    intro i hi
    rw [h _ (by omega),background,show ((j-24+↑i-j)%20).toNat = ((i+16)%20) by omega]
    exact (show ∀ i : Fin 24, seam.testBit i.val =
      (Weighted.code Weighted.pad).testBit ((i.val+16)%20) by decide +kernel) ⟨i,hi⟩
  | cons p w =>
    intro i hi
    have eq : ∀ p, ∀ i : Fin 24, seam.testBit i.val = (block p).testBit (132+i.val) :=
      by intro p;rcases p with ⟨a,b⟩;decide +revert +kernel
    rw [eq p ⟨i,hi⟩,h.1 _ (by dsimp;omega)]
    congr 1;dsimp;omega

theorem Tape.shift {y : Row} (h : Tape x j w) (d : Int)
    (same : ∀ i < j, y (i+d) = x i) : Tape y (j+d) w := by
  induction w generalizing j with
  | nil =>
    intro i hi
    rw [show i = i-d+d by omega,same _ (by omega),h _ (by omega)]
    congr 1;omega
  | cons p w ih =>
    rw [Tape,show j+d-156=j-156+d by omega]
    refine ⟨?_,ih h.2 (fun i hi => same _ (by omega))⟩
    intro i hi
    rw [h.1 _ hi,show j-156+d+↑i=j-156+↑i+d by omega,same _ (by omega)]

def quietTape (w : List Pair) := ∀ p ∈ w, on p = false

theorem Tape.steady (h : Tape x j w) (off : quietTape w) :
    ∀ i < j-24, frame x 12 i = x i := by
  induction w generalizing j with
  | nil =>
    have align (t : Nat) (i : Int) (hi : i+2*t < j) :
        frame x t i = frame background t (i-j) := by
      induction t generalizing i with
      | zero => rw [origin,origin];exact h _ (by omega)
      | succ t ih =>
        have tick (u : Row) (n : Nat) (v : Int) : frame u (n+1) v =
            localRule (frame u n v) (frame u n (v+1)) (frame u n (v+2)) := by
          simp only [frame,run,step];congr 1 <;> congr 1 <;> omega
        rw [tick,tick,ih _ (by omega),ih _ (by omega),ih _ (by omega),
          show i+1-j=i-j+1 by omega,show i+2-j=i-j+2 by omega]
    intro i hi
    rw [align _ _ (by omega),show 12=12*1 by rfl,Ruler.steady,h _ (by omega)]
  | cons p w ih =>
    intro i hi
    by_cases far : i < j-156-24
    · exact ih h.2 (fun q hq => off q (List.mem_cons_of_mem _ hq)) _ far
    have a := h.2.last
    have b := h.1
    rw [show j-156 = j-156-24+↑(24:Nat) by omega] at b
    have all := a.append b
    have k := all.after (m:=156) 12 (by decide)
    have eq : ∀ p : Pair, on p = false →
        agree 156 (evolve (join 1 24 seam (block p)) 12) (join 1 24 seam (block p)) = true := by
      intro p;rcases p with ⟨a,b⟩;decide +revert +kernel
    have z := k.replace (Nat.le_refl _) (eq p (off p (by simp)))
    let s := (i-(j-156-24)).toNat
    have e := (z s (by unfold s;omega)).symm.trans (all _ (by unfold s;omega))
    rw [show j-156-24+↑(12:Nat)+↑s=i+↑(12:Nat) by unfold s;omega,
      show j-156-24+↑s=i by unfold s;omega] at e
    exact e

private theorem crossed {target n a t : Nat} (h : Tape x j w) (off : quietTape w)
    (last : Has x (j-24) 24 seam) (input : Has x (j-24) n a)
    (ok : Weighted.verify seam target n a t = true) :
    Tape (run x (12*t)) (j+↑(12*t)) w ∧
    Has (run x (12*t)) (j+↑(12*t)) 16 target := by
  induction t generalizing x j n a with
  | zero =>
    simp only [Weighted.verify,Weighted.verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have reg := (Has.split (n:=24) (m:=16) (input.replace ok.1 ok.2)).2
    simpa [run] using And.intro h reg
  | succ t ih =>
    simp only [Weighted.verify,Weighted.verifyWidth,Bool.and_eq_true,decide_eq_true_eq] at ok
    have mid := Weighted.chunk_sound input 4 (by have := ok.1.1; omega)
    rw [show 3*4 = 12 by decide, show j-24+↑(12:Nat) = j+12-24 by omega] at mid
    have same := mid.replace ok.1.1 ok.1.2
    have moved : Tape (run x 12) (j+12) w := by
      apply h.shift 12
      intro i hi
      by_cases far : i < j-24
      · exact h.steady off i far
      have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (last _ (by omega))
      rwa [show j+12-24+↑(i-(j-24)).toNat = i+12 by omega,
        show j-24+↑(i-(j-24)).toNat = i by omega] at eq
    rw [Nat.mul_succ, show 12*t+12 = 12+12*t by omega,run_add,Int.natCast_add,← Int.add_assoc]
    exact ih moved same mid ok.2


theorem activate (h : Tape x j w) (off : quietTape w)
    (hot : on p = true) (a : Has x j 156 (block p)) :
    Tape (run x 12) (j+12) w ∧ Has (run x 12) (j+12) 16 0x8710 := by
  constructor
  · apply h.shift
    intro i hi
    by_cases far : i < j-24
    · exact h.steady off i far
    have b := h.last
    rw [show j=j-24+↑(24:Nat) by omega] at a
    have same := ((b.append a).after (m:=24) 12 (by decide)).replace (Nat.le_refl _) (preserves p)
    have eq := (same (i-(j-24)).toNat (by omega)).symm.trans (b _ (by omega))
    rwa [show j-24+↑(12:Nat)+↑(i-(j-24)).toNat = i+12 by omega,
      show j-24+↑(i-(j-24)).toNat = i by omega] at eq
  exact (a.after (m:=16) 12 (by decide)).replace (Nat.le_refl _) (launches p hot)

theorem pass (h : Tape x j w) (off : quietTape w) (a : Has x j 16 0x8710) :
    Weighted.Ready (run x (96*w.length))
      (j+↑(96*w.length)-156*↑w.length) (pulse true) [] := by
  induction w generalizing x j with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.add_zero,
      Int.sub_zero,run]
    refine ⟨?_,a⟩
    intro k i hi
    rw [h _ (by omega),background,show ((j-20*(↑k+1)+↑i-j)%20).toNat=i by omega]
  | cons p w ih =>
    have q := off p (by simp)
    have r : quietTape w := fun p hp => off p (List.mem_cons_of_mem _ hp)
    have combo := h.1.append (m:=16) (b:=0x8710)
      (by rw [show j-156+↑(156:Nat)=j by omega];exact a)
    have entry := h.2.last.append (m:=156+16) (b:=join 1 156 (block p) 0x8710)
      (by rw [show j-156-24+↑(24:Nat)=j-156 by omega];exact combo)
    obtain ⟨rem,output⟩ := crossed h.2 r h.2.last entry (transfers p q)
    have go := ih rem r output
    rw [List.length_cons,show 96*(w.length+1)=12*8+96*w.length by omega,run_add,
      show j+↑(12*8+96*w.length:Nat)-156*↑(w.length+1) =
        j-156+↑(12*8:Nat)+↑(96*w.length:Nat)-156*↑w.length by omega]
    exact go

def bound (w : List Pair) : Int := 156*↑w.length

def prefixWord : List Pair → Int → Row
  | [],j => fun i => background (i-j)
  | p::w,j => fun i =>
    if i < j-156 then prefixWord w (j-156) i else (block p).testBit (i-(j-156)).toNat

/-- The first list entry is the rightmost tile. -/
def row (w : List Pair) : Row := fun i =>
  if i < bound w then prefixWord w (bound w) i else background (i-bound w)

theorem prepared (w : List Pair) : Tape (row w) (bound w) w := by
  have claim (w : List Pair) (j : Int) (x : Row)
      (before : ∀ i<j, x i = prefixWord w j i) : Tape x j w := by
    induction w generalizing j with
    | nil => exact before
    | cons p w ih =>
      constructor
      · intro i hi
        rw [before _ (by omega),prefixWord];dsimp only;rw [if_neg (by omega),
          show (j-156+↑i-(j-156)).toNat=i by omega]
      apply ih
      intro i hi
      rw [before _ (by omega),prefixWord];dsimp only;rw [if_pos hi]
  exact claim w _ _ (fun i hi => if_pos hi)

theorem right (w : List Pair) (i : Int) (h : bound w ≤ i) :
    row w i = background (i-bound w) := if_neg (by omega)

theorem cut (u v : List Pair) (h : Tape x j (u++v)) :
    Tape x (j-156*↑u.length) v := by
  induction u generalizing j with
  | nil => simpa
  | cons p u ih =>
    rw [List.cons_append,Tape] at h
    rw [List.length_cons,show j-156*↑(u.length+1)=j-156-156*↑u.length by omega]
    exact ih h.2

theorem left (w : List Pair) (i : Int) (h : i < 0) :
    row w i = background i := by
  have k := cut w [] (x:=row w) (j:=bound w) (by simpa using prepared w)
  rw [bound,Int.sub_self] at k
  simpa using k i h

theorem split (u v : List Pair) (p : Pair) :
    Has (row (u++p::v)) (bound v) 156 (block p) ∧
    Tape (row (u++p::v)) (bound v) v := by
  have e := cut u (p::v) (prepared (u++p::v))
  rw [Tape,show bound (u++p::v)-156*↑u.length-156=bound v by
    simp only [bound,List.length_append,List.length_cons];omega] at e
  exact e

def start (v : List Pair) := 12+96*v.length

theorem emitted (u v : List Pair) (off : quietTape v) (hot : on p = true) :
    Weighted.Ready (run (row (u++p::v)) (start v)) (start v) (pulse true) [] := by
  obtain ⟨a,h⟩ := split u v p
  obtain ⟨t,r⟩ := activate h off hot a
  have z := pass t off r
  rw [start,run_add,show ↑(12+96*v.length:Nat)=bound v+12+↑(96*v.length:Nat)-156*↑v.length
    by unfold bound;omega]
  exact z

theorem reports (u v : List Pair) (off : quietTape v) (hot : on p = true) :
    alarm (run (row (u++p::v)) (36+240*v.length)) (-4) := by
  have h := (Ruler.advance (emitted u v off hot) (2+12*v.length)).reg
  rw [show ↑(start v)+(↑(12*(2+12*v.length):Nat):Int)-20*↑(2+12*v.length)=-4 by
    unfold start;omega] at h
  rw [show 36+240*v.length=start v+12*(2+12*v.length) by unfold start;omega,run_add]
  exact h

private theorem rperiod (w : List Pair) (i : Int) (hi : bound w-24 ≤ i) :
    frame (row w) 12 i = row w i := by
  have h (i : Int) (hi : bound w-24 ≤ i) : row w i = background (i-bound w) := by
    by_cases far : bound w ≤ i
    · exact right w i far
    let k := (i-(bound w-24)).toNat
    have t := (prepared w).last k (by unfold k;omega)
    rw [show bound w-24+↑k=i by unfold k;omega] at t
    have e : ∀ a : Fin 24, seam.testBit a.val = background (a.val-24:Int) := by decide +kernel
    rw [← t,e ⟨k,by unfold k;omega⟩]
    congr 1;dsimp only;unfold k;omega
  have align (t : Nat) (i : Int) (hi : bound w-24 ≤ i) :
      frame (row w) t i = frame background t (i-bound w) := by
    induction t generalizing i with
    | zero => rw [origin,origin];exact h i hi
    | succ t ih =>
      have tick (x : Row) (n : Nat) (j : Int) : frame x (n+1) j =
          localRule (frame x n j) (frame x n (j+1)) (frame x n (j+2)) := by
        simp only [frame,run,step];congr 1 <;> congr 1 <;> omega
      rw [tick,tick,ih _ hi,ih _ (by omega),ih _ (by omega),
        show i+1-bound w=i-bound w+1 by omega,show i+2-bound w=i-bound w+2 by omega]
  rw [align _ _ hi,show 12=12*1 by rfl,Ruler.steady,h i hi]

theorem quiet (off : quietTape w) : frame (row w) 12 = row w := by
  funext i
  by_cases far : i < bound w-24
  · exact (prepared w).steady off _ far
  exact rperiod w i (by omega)

private theorem comparison (w : List Pair) (off : quietTape w) :
    ∃ a b, (a && b)=false ∧ ∀ i ≤ (53:Int), row w i = Collision.row a b i := by
  by_cases nil : w = []
  · subst w
    refine ⟨false,true,rfl,?_⟩
    intro i hi
    by_cases lo : i < 0
    · rw [left _ _ lo,(tails _ _ _).1 lo]
    have eq : ∀ i : Fin 54, background i.val = Collision.row false true i.val := by decide +kernel
    rw [right [] _ (by simp [bound];omega),show bound []=0 by rfl,Int.sub_zero]
    simpa [Int.toNat_of_nonneg (show 0 ≤ i by omega),show max i 0 = i by omega] using eq ⟨i.toNat,by omega⟩
  have last : ∃ u z, w = u++z::[] := by
    induction w with
    | nil => contradiction
    | cons a w ih =>
      by_cases h : w=[]
      · subst w;exact ⟨[],a,rfl⟩
      obtain ⟨u,z,e⟩ := ih (by
        intro p hp;exact off p (List.mem_cons_of_mem _ hp)) h
      exact ⟨a::u,z,by rw [e,List.cons_append]⟩
  obtain ⟨u,z,rfl⟩ := last
  refine ⟨z.1,z.2,off z (by simp),?_⟩
  intro i hi
  by_cases lo : i < 0
  · rw [left _ _ lo,(tails _ _ _).1 lo]
  have h := (split u [] z).1 i.toNat (by omega)
  rw [show bound []+↑i.toNat=i by rw [show bound []=0 by rfl];omega] at h
  have e : ∀ z : Pair, ∀ t : Fin 54,
      (block z).testBit t.val = Collision.row z.1 z.2 t.val := by
    intro z;rcases z with ⟨a,b⟩;decide +revert +kernel
  rw [← h]
  simpa [Int.toNat_of_nonneg (show 0 ≤ i by omega),show max i 0 = i by omega] using e z ⟨i.toNat,by omega⟩

/-- All-negative inputs have no marker at the fixed detector at any tick. -/
theorem silent (off : quietTape w) (t : Nat) : ¬ alarm (run (row w) t) (-4) := by
  have reduce (s : Nat) : frame (row w) s = frame (row w) (s%12) := by
    induction s using Nat.strongRecOn with
    | ind s ih =>
      by_cases lt : s < 12
      · rw [Nat.mod_eq_of_lt lt]
      rw [show s=12+(s-12) by omega,add,quiet off,ih _ (by omega),
        show (12+(s-12))%12=(s-12)%12 by omega]
  obtain ⟨a,b,h,eq⟩ := comparison w off
  intro hit
  apply Collision.silent a b h (t%12) (-4-↑t+↑(t%12))
  intro i hi
  have e : (0x8710:Nat).testBit i = frame (row w) t (-4-↑t+↑i) := by
    rw [hit i hi,frame,show (-4:Int)-↑t+↑i+↑t=-4+↑i by omega]
  rw [e,reduce,frame,show (-4:Int)-↑t+↑(t%12)+↑i=-4-↑t+↑i+↑(t%12) by omega]
  exact light_cone (fun k _ hk => eq k (by omega))

theorem first (w : List Pair) (yes : ∃ p ∈ w, on p = true) :
    ∃ u p v, w=u++p::v ∧ on p = true ∧ quietTape v := by
  induction w with
  | nil => simp at yes
  | cons p w ih =>
    by_cases hot : ∃ q ∈ w, on q = true
    · obtain ⟨u,q,v,h,a,b⟩ := ih hot
      exact ⟨p::u,q,v,by rw [h,List.cons_append],a,b⟩
    obtain ⟨q,m,hq⟩ := yes
    have e : q=p := (List.mem_cons.mp m).resolve_right (fun k => hot ⟨q,k,hq⟩)
    refine ⟨[],p,w,rfl,e ▸ hq,?_⟩
    intro b hb
    cases h : on b
    · rfl
    exact False.elim (hot ⟨b,hb,h⟩)

/-- One fixed window on the infinite line reports whether one input set
shares a marked index with the other. -/
theorem detects (w : List Pair) :
    (∃ t, alarm (run (row w) t) (-4)) ↔ ∃ p ∈ w, on p = true := by
  constructor
  · rintro ⟨t,h⟩
    by_cases yes : ∃ p ∈ w, on p = true
    · exact yes
    apply False.elim
    apply silent _ t h
    intro p hp
    cases e : on p
    · rfl
    exact False.elim (yes ⟨p,hp,e⟩)
  intro h
  obtain ⟨u,p,v,rfl,hp,quiet⟩ := first w h
  exact ⟨_,reports u v quiet hp⟩

def period (w : List Pair) := 2^(156*w.length)*(1+8*w.length)

private theorem reset (w : List Pair) (j : Int) (hj : 0 ≤ j) :
    frame (row w) (12*period w) j = row w j := by
  let k := bound w-1
  have tail (i : Int) (hi : i < 0) :
      Cascade.frame (row w) k (0+12) i = Cascade.frame (row w) k 0 i := by
    have h := rperiod w (k-i) (by unfold k;omega)
    unfold frame at h
    unfold Cascade.frame
    rw [show k+↑(0+12:Nat)-i=k-i+↑(12:Nat) by omega,
      show k+↑(0:Nat)-i=k-i by omega,run,h]
  have one (t : Nat) :
      frame (row w) (t+12*2^(156*w.length)) j = frame (row w) t j := by
    have h := Cascade.repeat_from_tail _ _ _ _ tail (156*w.length) t (k-j)
      (by unfold k bound;omega)
    simp only [Cascade.frame,Nat.zero_add] at h
    unfold frame
    rw [show k+↑(t+12*2^(156*w.length))-(k-j)=j+↑(t+12*2^(156*w.length)) by omega,
      show k+↑t-(k-j)=j+↑t by omega] at h
    exact h
  have many (n : Nat) :
      frame (row w) (12*2^(156*w.length)*n) j = row w j := by
    induction n with
    | zero => rw [Nat.mul_zero,origin]
    | succ n ih => rw [Nat.mul_succ,one,ih]
  rw [period,← Nat.mul_assoc]
  exact many _

/-- All inputs of the same length use the same period bound. The active
index determines the delay before the marker reaches the unused tail. -/
def engine (u v : List Pair) (off : quietTape v) (hot : on p = true) : Engine where
  x := row (u++p::v)
  period := period (u++p::v)
  delay := 1+8*v.length
  flag := true
  fast := by
    have e : 1+8*(u++p::v).length ≤ period (u++p::v) :=
      Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    simp only [List.length_append,List.length_cons] at e
    omega
  reset := reset _
  left := by
    intro k i hi
    rw [left _ _ (by omega),background]
    congr 1;omega
  launch := by
    rw [show 12*(1+8*v.length)=start v by unfold start;omega]
    exact emitted u v off hot


/-- The same predicate distinguishes pure translation from the start
of writes arbitrarily far into the moving tape. -/
theorem grows (w : List Pair) : reaches (row w) ↔ ∃ p ∈ w, on p = true := by
  constructor
  · intro h
    by_cases yes : ∃ p ∈ w, on p = true
    · exact yes
    have off : quietTape w := by
      intro p hp
      cases e : on p
      · rfl
      exact False.elim (yes ⟨p,hp,e⟩)
    obtain ⟨j,_,m,_,diff⟩ := h 0
    have still (m : Nat) : frame (row w) (12*m) = row w := by
      induction m with
      | zero => exact origin _
      | succ m ih => rw [Nat.mul_succ,add,ih,quiet off]
    exact False.elim (diff (congrFun (still m) j))
  intro h
  obtain ⟨u,p,v,rfl,hot,off⟩ := first w h
  let e := engine u v off hot
  intro N
  refine ⟨site (e.tap N),?_,e.period*2^N,?_,(e.edge N).1⟩
  · have := e.distance N
    unfold site;omega
  exact Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) e.fast) (Nat.pow_pos (by decide : 0<2))

private theorem same_tape {x y : Row} (a : Tape x j w) (b : Tape y j w) :
    ∀ i < j, x i = y i := by
  induction w generalizing j with
  | nil => exact fun i hi => (a i hi).trans (b i hi).symm
  | cons p w ih =>
    intro i hi
    by_cases k : i < j-156
    · exact ih a.2 b.2 i k
    have h := (a.1 (i-(j-156)).toNat (by omega)).symm.trans (b.1 _ (by omega))
    rwa [show j-156+↑(i-(j-156)).toNat=i by omega] at h

private theorem exclude {z n a t : Nat} {y : Row} {b q : Int}
    (h : Has y b n a) (fit : z+16+2*t ≤ n) (whereAt : b+t+↑z=q)
    (neg : agree 16 (evolve a t >>> z) 0x8710 = false) :
    ¬ alarm (run y t) q := by
  intro hit
  have data := h.after (m:=z+16) t fit
  have eq : agree 16 (evolve a t >>> z) 0x8710 = true := by
    apply beq_iff_eq.mpr
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,ones_bit]
    by_cases small : k < 16
    · rw [hit k small,data _ (by omega),show b+↑t+↑(z+k)=q+↑k by omega]
    simp [small]
  exact Bool.false_ne_true (neg.symm.trans eq)

private theorem early (u v : List Pair) (off : quietTape v) (hot : on p = true)
    (t : Nat) (ht : t < start v) : ¬ alarm (run (row (u++p::v)) t) (-4) := by
  by_cases e : v = []
  · subst v
    have s : t < 12 := by simpa [start] using ht
    have a : Has (row (u++p::[])) (-20) 20 pad := by
      intro i hi
      rw [left _ _ (by omega),background,show (((-20:Int)+↑i)%20).toNat=i by omega]
      rfl
    have b := (split u [] p).1
    rw [show bound []=(-20:Int)+↑(20:Nat) by rfl] at b
    have check : ∀ t : Fin 12,
        agree 16 (evolve (join 1 20 pad (block (true,true))) t.val >>> (16-t.val)) 0x8710 =
          false := by decide +kernel
    have hp : p=(true,true) := by
      rcases p with ⟨a,b⟩;simp [on] at hot;rw [hot.1,hot.2]
    subst p
    exact exclude (a.append b) (z:=16-t) (by omega) (by omega) (check ⟨t,s⟩)
  have n : 0 < v.length := List.length_pos_iff.mpr e
  intro hit
  apply silent off t
  intro i hi
  rw [hit _ hi]
  apply light_cone
  intro k low high
  apply same_tape (split u v p).2 (prepared v)
  unfold bound start at *
  omega

private theorem location (x : Row) (j : Int) (t : Nat) (i : Int) :
    run (fun k => x (j+k)) t i = run x t (j+i) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    simp only [run,step,ih]
    congr 1 <;> congr 1 <;> omega

private theorem background_left (h : Weighted.Ready x j (pulse true) [])
    (i : Int) (hi : i<0) : x (j+i) = background i := by
  let k := ((-i-1)/20).toNat
  let r := (i%20).toNat
  have a := h.tape k r (by unfold r;omega)
  rw [show j-20*(↑k+1)+↑r=j+i by unfold k r;omega] at a
  exact a.symm

private def incoming (v : Nat) := join 1 40 CountRail.guard (join 1 16 0x8710 v)

private theorem negative : ∀ d : Fin 3, ∀ t : Fin 12, ∀ k : Fin 8,
    agree 16 (evolve (incoming k.val) t.val >>> (40-8*(d.val+1)-t.val)) 0x8710 = false := by
  decide +kernel

/-- At the fixed detector there are no earlier reports between the
twelve-tick positions of the moving marker, irrespective of the wake. -/
private theorem approaching (h : Weighted.Ready x j (pulse true) [])
    (d r : Nat) (pos : 0 < d) (lt : r < 12) :
    ¬ alarm (run x r) (j-8*(d:Int)) := by
  by_cases far : 4 ≤ d
  · intro hit
    apply Collision.silent false false rfl r (-8*(d:Int))
    intro i hi
    rw [hit i hi,show j-8*(d:Int)+↑i=j+(-8*(d:Int)+↑i) by omega,← location]
    refine light_cone (fun k _ hk => ?_)
    exact (background_left h k (by omega)).trans ((tails false false k).1 (by omega)).symm
  let k := pack (fun i => x (j+16+↑i)) 3
  have kl : k<8 := pack_lt _ _
  have back : Has x (j-40) 40 CountRail.guard := by
    intro i hi
    rw [show j-40+↑i=j+(↑i-40) by omega,background_left h _ (by omega)]
    exact (show ∀ i : Fin 40, CountRail.guard.testBit i.val = background (i.val-40:Int)
      by decide +kernel) ⟨i,hi⟩
  have v : Has x (j+↑(16:Nat)) 3 k := by
    intro i hi
    simp [k,pack_bit,hi]
  have b : Has x (j-40) 59 (incoming k) :=
    back.append (m:=16+3) (b:=join 1 16 0x8710 k)
      (by rw [show j-40+↑(40:Nat)=j by omega];exact h.reg.append v)
  have neg := negative ⟨d-1,by omega⟩ ⟨r,lt⟩ ⟨k,kl⟩
  simp only [show d-1+1=d by omega] at neg
  exact exclude b (z:=40-8*d-r) (by omega) (by omega) neg

/-- A list in physical order has k inactive pairs before its first true
pair. The fixed detector first reports at exactly 36 + 240 k. -/
theorem first_tick (u v : List Pair) (off : quietTape v) (hot : on p = true) :
    let t := 36+240*v.length
    alarm (run (row (u++p::v)) t) (-4) ∧
      ∀ s < t, ¬ alarm (run (row (u++p::v)) s) (-4) := by
  refine ⟨reports u v off hot,?_⟩
  intro s hs
  by_cases small : s < start v
  · exact early u v off hot s small
  let n := (s-start v)/12
  let r := (s-start v)%12
  let d := 2+12*v.length-n
  have eq : s = start v + 12*n + r := by unfold n r;omega
  have pos : 0 < d := by unfold d n start at *;omega
  have go := Ruler.advance (emitted u v off hot) n
  have no := approaching go d r pos (by unfold r;omega)
  rw [show ↑(start v)+↑(12*n:Nat)-(20:Int)*↑n-8*↑d=(-4:Int) by
    unfold d n start at *;omega] at no
  rw [eq,run_add,run_add]
  exact no

end Rule30.Collision.Chain
