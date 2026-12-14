import Rule30.TappedDirect

/-!
A deterministic reader of the recurring write. At arrival the selector
is the new output of the previous group. The next ten samples determine
the wait and the duration of the selected write. The
reader never looks beyond a write to decide when to sample it.
-/
namespace Rule30.Ruler.Tapped.Flow

structure Setting where
  stride : Nat
  base : Bool
deriving DecidableEq

structure Decision where
  active : Bool
  delayed : Bool
  setting : Setting
deriving DecidableEq

def Decision.wait (u : Decision) :=
  (if u.setting.stride<5 then 20 else 16)+(if u.delayed then 2 else 0)
def Decision.cost (u : Decision) := u.wait + u.setting.stride

/-- Three consecutive unmodified taps, in increasing tap order. -/
abbrev View := Nat → Bool × Bool × Bool
def trace (q : Tracks) : View := fun n => (q.a n,q.b n,q.d n)

def options : List Setting :=
  [⟨1,false⟩,⟨1,true⟩,⟨3,false⟩,⟨3,true⟩,⟨5,false⟩,⟨5,true⟩,⟨7,false⟩,⟨7,true⟩]

abbrev Hit (v : View) (p : Setting) (n : Nat) :=
  (v n).2.1=p.base →
  (v (n+p.stride)).2.1=((v n).2.1 ^^ ((v n).1)) ∧
  (v (n+p.stride)).2.2=((v n).2.2 ^^ !((v n).1))

def test (v : View) (p : Setting) := decide (∀ n : Fin 4, Hit v p n.val)
def pick (f : Setting → Bool) : List Setting → Setting
  | [] => ⟨1,false⟩
  | p::ps => if f p then p else pick f ps

def setting (v : View) := pick (test v) options
def decision (v : View) : Decision :=
  let p := setting v
  ⟨(v 0).1,(v 0).2.1 ^^ p.base,p⟩

private theorem limited {p : Setting} (h : p∈options) : p.stride=1 ∨ p.stride=3 ∨ p.stride=5 ∨ p.stride=7 := by
  rcases p with ⟨s,a⟩
  simp [options] at h
  dsimp only
  rcases h with h|h|h|h|h|h|h|h <;> omega

private theorem available {s : Nat} (h : s=1 ∨ s=3 ∨ s=5 ∨ s=7) (a : Bool) :
    (⟨s,a⟩ : Setting) ∈ options := by
  rcases h with rfl|rfl|rfl|rfl <;> cases a <;> decide

private theorem picked {f : Setting → Bool} {ps : List Setting} (h : ∃ p∈ps, f p=true) :
    pick f ps ∈ ps ∧ f (pick f ps)=true := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    rw [pick]
    split
    · exact ⟨List.mem_cons_self,by assumption⟩
    rename_i n
    obtain ⟨u,a,b⟩ := h
    rcases List.mem_cons.mp a with e|e
    · rw [e] at b;contradiction
    obtain ⟨x,y⟩ := ih ⟨u,e,b⟩
    exact ⟨List.mem_cons_of_mem _ x,y⟩

private theorem same_pick {f g : Setting → Bool} {ps : List Setting}
    (h : ∀ p∈ps, f p=g p) : pick f ps=pick g ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [pick,pick,h p List.mem_cons_self,ih (fun q e => h q (List.mem_cons_of_mem p e))]

/-- The command, including the wait, uses only the arrival and the
following ten local samples. -/
theorem causal {v w : View} (h : ∀ n ≤ 10, v n=w n) : decision v=decision w := by
  have same : setting v=setting w := by
    apply same_pick
    intro p hp
    have a := limited hp
    unfold test
    rw [decide_eq_decide]
    apply forall_congr'
    intro j
    unfold Hit
    rw [h j.val (by omega),h (j.val+p.stride) (by omega)]
  rw [decision,decision,h 0 (by omega),same]

variable (q : Tracks)

private theorem four (p : Setting) (n : Nat) :
    Hit (trace q) p (n+4) ↔ Hit (trace q) p n := by
  dsimp only [Hit,trace]
  rw [show n+4+p.stride=n+p.stride+4 by omega,q.b2.double n,
    q.b2.double (n+p.stride),q.d4 n,q.d4 (n+p.stride),
    show n+4=n+(1+1)+(1+1) by omega,q.a1.double,q.a1.double]
  have t (a b c : Bool) : ((!a)=(!b ^^ c)) ↔ a=(b ^^ c) := by decide +revert +kernel
  rw [t]

private theorem all (p : Setting) :
    test (trace q) p=true ↔ ∀ n, Hit (trace q) p n := by
  simp only [test,decide_eq_true_eq]
  constructor
  · intro a n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases sm : n<4
      · exact a ⟨n,sm⟩
      obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
      exact (four q p k).mpr (ih k (by omega))
  exact fun a n => a n.val

private theorem rotation (p : Setting) (m : Nat) :
    test (trace (q.later m)) p=test (trace q) p := by
  rw [Bool.eq_iff_iff,all,all]
  have e (k : Nat) : Hit (trace (q.later m)) p k ↔ Hit (trace q) p (m+k) := by
    simp only [Hit,trace,Tracks.later,Nat.add_assoc]
  have z (j k : Nat) : Hit (trace q) p (k+4*j) ↔ Hit (trace q) p k := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ,← Nat.add_assoc,four,ih]
  constructor
  · intro h n
    have t := (e (n+3*m)).mp (h _)
    rw [show m+(n+3*m)=n+4*m by omega,z] at t
    exact t
  exact fun h n => (e n).mpr (h _)

def config := setting (trace q)
def command := decision (trace q)

theorem rotated (m : Nat) : config (q.later m)=config q :=
  same_pick (fun p _ => rotation q p m)

theorem valid : (config q).stride=1 ∨ (config q).stride=3 ∨
    (config q).stride=5 ∨ (config q).stride=7 := by
  obtain ⟨s,hs,b,h⟩ := q.direct
  have e : ∃ u∈options, test (trace q) u=true :=
    ⟨⟨s,b⟩,available hs b,(all q _).mpr h⟩
  exact limited (picked e).1

theorem programmed : q.Choose (config q).stride (config q).base := by
  obtain ⟨s,hs,b,h⟩ := q.direct
  have e : ∃ u∈options, test (trace q) u=true :=
    ⟨⟨s,b⟩,available hs b,(all q _).mpr h⟩
  exact (all q _).mp (picked e).2

theorem bounds : 21≤(command q).cost ∧ (command q).cost≤25 := by
  change 21 ≤ (command q).wait+(config q).stride ∧ (command q).wait+(config q).stride≤25
  have a := valid q
  have eq : (command q).setting=config q := rfl
  unfold Decision.wait
  rw [eq]
  split <;> split <;> omega

theorem selected :
    let u := command q
    q.a u.wait=q.a 0 ∧ q.b u.wait=u.setting.base := by
  let p := config q
  have a (n : Nat) (h : n%2=0) : q.a n=q.a 0 := by
    have e := q.lowX n
    simp [Tracks.u,h] at e
    exact e
  have b (n : Nat) : q.b (4*n)=q.b 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ,q.b2.double,ih]
  have t (n : Nat) : q.b (4*n+2)= !q.b 0 := (q.b2 _).trans (by rw [b])
  let u := (if p.stride<5 then 20 else 16)+(if q.b 0 ^^ p.base then 2 else 0)
  change q.a u=q.a 0 ∧ q.b u=p.base
  have g (n : Nat) : q.a (4*n)=q.a 0 ∧ q.a (4*n+2)=q.a 0 :=
    ⟨a _ (by omega),a _ (by omega)⟩
  unfold u
  rw [show 20=4*5 by decide,show 16=4*4 by decide]
  split <;> cases h : q.b 0 <;> cases x : p.base <;>
    simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false,if_true,
      Bool.false_eq_true,if_false,Nat.add_zero,t 4,t 5,b 4,b 5,h,(g 4).1,(g 4).2,
      (g 5).1,(g 5).2,and_self]

theorem writes :
    let u := command q
    q.b u.cost=(q.b u.wait ^^ u.active) ∧
    q.d u.cost=(q.d u.wait ^^ !u.active) := by
  obtain ⟨a,b⟩ := selected q
  have e := programmed q (command q).wait b
  rw [a] at e
  exact e

theorem command_later (m : Nat) :
    command (q.later m) =
      ⟨q.a m,q.b m ^^ (config q).base,config q⟩ := by
  change (⟨q.a (m+0),
    q.b (m+0) ^^ (config (q.later m)).base,config (q.later m)⟩ : Decision)=_
  rw [rotated,Nat.add_zero]

end Rule30.Ruler.Tapped.Flow
