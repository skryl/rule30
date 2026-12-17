import Rule30.BlockCut

/-!
A finite check for the prefix of any sufficiently old left edge.
At a given site an earlier error disappears as soon as its immediate
western neighbour is high. A small list covers the exceptional sites
where a choice can persist.
-/
namespace Rule30.BlockCut
open Center

def westStep (v : Nat) := (v <<< 2) ^^^ ((v <<< 1) ||| v)

def lights (v : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => (v <<< 1) ||| lights (westStep v) r

def leftIter (v : Nat) : Nat → Nat
  | 0 => v
  | r+1 => westStep (leftIter v r)

def mask : List Nat → Nat
  | [] => 0
  | i::is => 2^i ||| mask is

structure Palette where
  width : Nat
  wait : Nat
  words : List Nat
  splits : List Nat

def fits (n u v : Nat) := decide (u % 2^n = v % 2^n)

def Palette.verify (a : Palette) :=
  decide (0<a.wait) && a.words.any (fun x => x.testBit 0) &&
  a.words.all (fun x =>
    a.words.any (fits a.width (westStep x)) &&
    decide ((lights x a.wait ||| mask (0::a.splits)) % 2^a.width = 2^a.width-1) &&
    a.splits.all (fun i => a.words.any (fun y => fits i x y && (x.testBit i ^^ y.testBit i))))

def along (x : Row) (a : Int) (t : Nat) (i : Nat) := run x t (a-t+↑i)

def Has (x : Row) (a : Int) (t v n : Nat) :=
  ∀ i < n, along x a t i = v.testBit i

variable {x : Row} {a : Int} {t v i n r w : Nat} {s : Palette}

private theorem match_low (e : fits n v w = true) (lt : i<n) :
    v.testBit i = w.testBit i := by
  have z := congrArg (fun m : Nat => m.testBit i) (of_decide_eq_true e :
    v % 2^n = w % 2^n)
  simpa [Nat.testBit_mod_two_pow,lt] using z

theorem edge_succ (e : Edge x a) (t i : Nat) :
    along x a (t+1) i =
    ((decide (2≤i) && along x a t (i-2)) ^^
      ((decide (1≤i) && along x a t (i-1)) || along x a t i)) := by
  unfold along
  rw [run,step,localRule]
  match i with
  | 0 =>
    rw [(e.after t).2 _ (by omega),(e.after t).2 _ (by omega)]
    simp [show a-((t:Int)+1)+1 = a-(t:Int) by omega]
  | 1 =>
    rw [(e.after t).2 _ (by omega)]
    simp [show a-((t:Int)+1)+1=a-↑t by omega]
  | i+2 =>
    rw [decide_eq_true (by omega),decide_eq_true (by omega),
      Bool.true_and,Bool.true_and]
    congr 2 <;> first | omega | (congr 1;omega)

theorem Has.step (h : Has x a t v n) (e : Edge x a) : Has x a (t+1) (westStep v) n := by
  intro j hj
  rw [edge_succ e,westStep,Nat.testBit_xor,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,h j hj,h (j-1) (by omega),h (j-2) (by omega)]

theorem Has.later (h : Has x a t v n) (e : Edge x a) (r : Nat) :
    Has x a (t+r) (leftIter v r) n := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.step e

theorem Has.cover (h : Has x a t v n) (p : s.verify=true) (inS : v∈s.words)
    (le : n ≤ s.width) (e : Edge x a) (r : Nat) :
    ∃ w ∈ s.words, Has x a (t+r) w n := by
  induction r with
  | zero => exact ⟨v,inS,h⟩
  | succ r ih =>
    obtain ⟨y,b,c⟩ := ih
    simp only [Palette.verify,Bool.and_eq_true,List.all_eq_true] at p
    have q := (p.2 y b).1.1
    obtain ⟨z,d,f⟩ := List.any_eq_true.mp q
    exact ⟨z,d,fun j hj => ((c.step e) j hj).trans (match_low f (by omega))⟩

private theorem light_at (pos : 0<i) (h : (lights v r).testBit i=true) :
    ∃ k<r, (leftIter v k).testBit (i-1)=true := by
  induction r generalizing v with
  | zero => simp [lights] at h
  | succ r ih =>
    rw [lights,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (show i≥1 by omega),
      Bool.true_and,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨0,by omega,h⟩
    obtain ⟨k,b,c⟩ := ih h
    have comm (k : Nat) : leftIter v (k+1) = leftIter (westStep v) k := by
      induction k with
      | zero => rfl
      | succ k he => exact congrArg westStep he
    exact ⟨k+1,by omega,by rw [comm];exact c⟩

private theorem mask_mem (l : List Nat) (h : (mask l).testBit i=true) : i∈l := by
  induction l with
  | nil => simp [mask] at h
  | cons j l ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true] at h
    rcases h with h|h
    · simp [of_decide_eq_true h]
    · exact List.mem_cons_of_mem j (ih h)

theorem Palette.extend (p : s.verify=true) (e : Edge x a) (h : Has x a t v n)
    (inS : v∈s.words) (lo : 0<n) (lt : n<s.width) :
    ∃ w ∈ s.words, Has x a (t+s.wait) w (n+1) := by
  have q := p
  simp only [Palette.verify,Bool.and_eq_true,List.all_eq_true] at q
  have h1 := of_decide_eq_true (q.2 v inS).1.2
  have hit := congrArg (fun z : Nat => z.testBit n) h1
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    Nat.testBit_or,decide_eq_true lt,Bool.true_and,Bool.or_eq_true] at hit
  rcases hit with yes|yes
  · obtain ⟨k,b,c⟩ := light_at lo yes
    have haveAll : Has x a (t+k+1) (leftIter v (k+1)) (n+1) := by
      intro i hi
      by_cases l : i<n
      · exact (h.later e (k+1)) i l
      rw [show i=n by omega,edge_succ e,leftIter,westStep,Nat.testBit_xor,
        Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
        (h.later e k) (n-2) (by omega),(h.later e k) (n-1) (by omega),
        c]
      simp [show 1≤n by omega]
    have rotate (r : Nat) : ∃ w ∈ s.words, ∀ i<s.width,
        (leftIter v r).testBit i = w.testBit i := by
      induction r with
      | zero => exact ⟨v,inS,fun _ _ => rfl⟩
      | succ r ih =>
        obtain ⟨u,g,hg⟩ := ih
        obtain ⟨y,z,ze⟩ := List.any_eq_true.mp ((q.2 u g).1.1)
        refine ⟨y,z,fun i hi => Eq.trans ?_ (match_low ze hi)⟩
        simp only [leftIter,westStep,Nat.testBit_xor,Nat.testBit_or,
          Nat.testBit_shiftLeft,hg i hi,hg (i-2) (by omega),hg (i-1) (by omega)]
    obtain ⟨w,g,m⟩ := rotate (k+1)
    have step : Has x a (t+(k+1)) w (n+1) :=
      fun i hi => (haveAll i hi).trans (m _ (by omega))
    rw [show t+s.wait=t+(k+1)+(s.wait-(k+1)) by omega]
    exact step.cover p g (by omega) e _
  · have r : n∈s.splits := by simpa [Nat.ne_of_gt lo] using mask_mem _ yes
    obtain ⟨u,b,g⟩ := List.any_eq_true.mp ((q.2 v inS).2 n r)
    rw [Bool.and_eq_true] at g
    by_cases a0 : along x a t n=v.testBit n
    · apply Has.cover (v:=v) (t:=t) _ p inS (by omega) e
      intro i hi
      by_cases j : i=n
      · rwa [j]
      exact h _ (by omega)
    · apply Has.cover (v:=u) (t:=t) _ p b (by omega) e
      intro i hi
      by_cases j : i=n
      · rw [j]
        exact (show ∀ a b c : Bool, a≠b → (b ^^ c)=true → a=c by decide) _ _ _ a0 g.2
      exact (h i (by omega)).trans (match_low g.1 (by omega))


/-- The listed words cover the whole width after a uniform delay, even
though the data east of that interval were arbitrary. -/
theorem Palette.mature (p : s.verify=true) (e : Edge x a)
    (lt : 0<s.width) (old : s.wait*s.width ≤ t) :
    ∃ v ∈ s.words, Has x a t v s.width := by
  have prove (n : Nat) (lo : 0<n) (le : n≤s.width) (t : Nat) (ge : s.wait*n≤t) :
      ∃ v ∈ s.words, Has x a t v n := by
    induction n generalizing t with
    | zero => omega
    | succ n ih =>
      by_cases b : n=0
      · subst n
        simp only [Palette.verify,Bool.and_eq_true] at p
        obtain ⟨u,g,h⟩ := List.any_eq_true.mp p.1.2
        refine ⟨u,g,fun i hi => ?_⟩
        rw [show i=0 by omega,along,Int.natCast_zero,Int.add_zero,h]
        exact (e.after t).1
      rw [Nat.mul_succ] at ge
      obtain ⟨v,g,m⟩ := ih (by omega) (by omega) (t-s.wait) (by omega)
      have j := p
      have u := Palette.extend j e m g (by omega) le
      rwa [Nat.sub_add_cancel (by omega : s.wait≤t)] at u
  exact prove _ lt (by omega) t old

end Rule30.BlockCut
