import Rule30.TransitTimeBits
import Rule30.TransitCatalog

/-!
Under prefix transitivity, any finite list of requests on independent
strips admits a common physical readout time if and only if their
actions have control words of a common length. Initial and final
exterior prefixes may be prescribed independently on every strip.
-/
namespace Rule30.Transit.Synchrony
open Arithmetic Integrals

structure Request where
  width : Nat
  program : Word
  startWidth : Nat
  start : X
  endWidth : Nat
  finish : X

def Free (a : Request) (L : Nat) : Prop :=
  ∃ w : Word, w.length = L ∧ Equivalent a.width w a.program

def Ready (a : Request) (x : X) (t : Nat) : Prop :=
  Near a.startWidth a.start x ∧ Near a.endWidth a.finish (steps x t) ∧
    Equivalent a.width (path x t) a.program

def Runs (a : Request) (t : Nat) : Prop := ∃ x, Ready a x t

theorem Ready.output {a : Request} {x : X} {t : Nat} (e : Ready a x t)
    (b : Tape) (i : Nat) (lt : i < a.width) :
    run (seed a.width x b) t (t-(i:Int)) = scan a.program b i :=
  (register _ _ _ _ _ lt).trans (e.2.2 b i lt)

theorem Runs.free {a : Request} {t : Nat} (e : Runs a t) : Free a t := by
  obtain ⟨x,_,_,eq⟩ := e
  exact ⟨path x t,path_length _ _,eq⟩

theorem restrict_mod {a b h k : Nat} (e : a % 2^h = b % 2^h) (le : k ≤ h) :
    a % 2^k = b % 2^k := by
  rw [← Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow 2 le), e,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)]

theorem Free.later {a : Request} {L t : Nat} (f : Free a L) (lt : L ≤ t)
    (eq : t % 2^a.width = L % 2^a.width) : Free a t := by
  obtain ⟨w,rfl,v⟩ := f
  let p := 2^a.width
  let q := t/p - w.length/p
  have u : t = w.length + p*q := by
    have s := Nat.mod_add_div t p
    have z := Nat.mod_add_div w.length p
    change t%p = w.length%p at eq
    unfold q
    rw [Nat.mul_sub]
    omega
  let s : Signal := (false,false)
  refine ⟨w ++ List.replicate (p*q) s,by simp [u.symm],?_⟩
  intro y
  rw [scan_append]
  have same : scan (List.replicate (p*q) s) (scan w y) =
      iterate (act s) (p*q) (scan w y) := by
    generalize p*q = n
    generalize scan w y = b
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change scan _ (act s b) = _
      rw [ih]
      simpa [Nat.add_comm] using (iterate_add (act s) 1 n b).symm
  rw [same]
  exact fun i hi => ((control s).repeats a.width q _ i hi).trans (v y i hi)

theorem Free.hit {a : Request} {L : Nat} (f : Free a L) (tr : Transitive) (h : Nat) :
    ∃ t, L ≤ t ∧ t % 2^h = L % 2^h ∧ Runs a t := by
  obtain ⟨w,len,eq⟩ := f
  let D : Domain := Near a.endWidth a.finish
  have o : IsOpen D := fun x hx => ⟨a.endWidth,fun _ e => Near.trans hx e⟩
  let m := a.width + 2^(L+h)+1
  obtain ⟨x,lo,g⟩ := dense_actions tr o (x:=a.finish) (Near.refl _ _) m a.startWidth a.start
  obtain ⟨t,hi,c⟩ := g w
  have e : t % 2^(L+h) = L % 2^(L+h) := by
    have p := path_mod (h:=L+h) c (by unfold m;omega)
    rwa [len] at p
  have le : L < 2^(L+h) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by decide) (by omega))
  have u := (Nat.mod_le t (2^(L+h)))
  rw [e,Nat.mod_eq_of_lt le] at u
  exact ⟨t,u,restrict_mod e (by omega),x,lo,hi,fun b i lt =>
    (c b i (by unfold m;omega)).trans (eq b i lt)⟩

private theorem cyclic {x : X} {p : Nat} (e : steps x p = x) (t : Nat) :
    steps x t = steps x (t%p) := by
  have q := return_mul x p e (t/p)
  have s : t = p*(t/p)+t%p := by rw [Nat.add_comm,Nat.mod_add_div]
  calc
    steps x t = steps x (p*(t/p)+t%p) := congrArg _ s
    _ = _ := by rw [steps_add,q]

theorem Ready.repeat {a : Request} {x : X} {t : Nat} (e : Ready a x t) :
    ∃ h, ∀ u, u % 2^h = t % 2^h → Ready a x u := by
  obtain ⟨n,b⟩ := x.property
  let h := n+a.width
  have agree (z : X) (bz : ∀ i, h ≤ i → z.val i = false) (u : Nat)
      (q : u % 2^h = t % 2^h) : steps z u = steps z t := by
    have p := support_period z h bz
    rw [cyclic p u,cyclic p t,q]
  refine ⟨h,fun u q => ⟨e.1,?_,?_⟩⟩
  · rw [agree x (fun i hi => b _ (by unfold h at hi;omega)) u q]
    exact e.2.1
  intro v i hi
  have blank : ∀ j, h ≤ j → (data a.width v x).val j = false := by
    intro j hj
    unfold h at hj
    simp only [data,if_neg (by omega : ¬ j < a.width),b (j-a.width) (by omega)]
  have p := agree _ blank u q
  rw [steps_data,steps_data] at p
  have l := congrArg (fun z : X => z.val (a.width-1-i)) p
  simp only [data,if_pos (by omega : a.width-1-i < a.width),
    show a.width-1-(a.width-1-i)=i by omega] at l
  exact l.trans (e.2.2 v i hi)

def span : List Request → Nat
  | [] => 0
  | a::r => a.width + span r

theorem within {a : Request} {jobs : List Request} (e : a ∈ jobs) :
    a.width ≤ span jobs := by
  induction jobs with
  | nil => simp at e
  | cons b r ih =>
    rw [span]
    rcases List.mem_cons.mp e with rfl|h
    · omega
    have := ih h
    omega

/-- The witnesses for the different strips may use different
exteriors. The readout tick is common and can be forced to agree
with the supplied length modulo any specified power of two. -/
theorem synchronize (tr : Transitive) (jobs : List Request) (L h : Nat)
    (ok : ∀ a, a ∈ jobs → Free a L) :
    ∃ t, L ≤ t ∧ t % 2^h = L % 2^h ∧ ∀ a, a ∈ jobs → Runs a t := by
  induction jobs generalizing L h with
  | nil => exact ⟨L,Nat.le_refl _,rfl,by simp⟩
  | cons a jobs ih =>
    obtain ⟨t,le,eq,x,ready⟩ := (ok a (by simp)).hit tr (h+span jobs)
    obtain ⟨r,p⟩ := ready.repeat
    have rest (b : Request) (hb : b ∈ jobs) : Free b t :=
      (ok b (List.mem_cons_of_mem _ hb)).later le
        (restrict_mod eq (Nat.le_trans (within hb) (Nat.le_add_left _ _)))
    obtain ⟨u,lt,v,q⟩ := ih t (h+r) rest
    refine ⟨u,Nat.le_trans le lt,(restrict_mod v (by omega)).trans
      (restrict_mod eq (by omega)),fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl|l
    · exact ⟨x,p u (restrict_mod v (by omega))⟩
    exact q b l

theorem common_iff (tr : Transitive) (jobs : List Request) :
    (∃ t, ∀ a, a ∈ jobs → Runs a t) ↔ (∃ t, ∀ a, a ∈ jobs → Free a t) := by
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t,fun a h => (e a h).free⟩
  · rintro ⟨t,e⟩
    obtain ⟨u,_,_,d⟩ := synchronize tr jobs t 0 e
    exact ⟨u,d⟩

end Rule30.Transit.Synchrony
