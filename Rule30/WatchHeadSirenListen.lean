import Rule30.WatchHeadSirenWindow

/-! All sampling conditions are spatial. At a low station the raw
guard labels the next interval, and a low at the armed input is
equivalent to a report at its other end. No timing gate is external. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower
open Pulse (Word)
open CTS (Program)
open Ruler (frame)
open Watched.Control (ground field clock push column backward periodic)

open Watched (alarm)
open Watched.Control (Gap act jump gate First build tape shove head)

def intake (x : Row) := enable x ∧ x 2=false

def awake (x : Row) := ∃ l v, x=base l v ∧ v.testBit 0=false

def listening (x : Row) := ∃ l v, x=base l v

def quiet (x : Row) (j : Nat) := ∀ t<j, ¬alarm.fires (run x t)

theorem guard (x : Row) (a : x 0=false) (b : x 1=false)
    (c : x 3=false) (d : x 4=true) (e : x 5=false) : enable x := by
  refine ⟨a,b,?_⟩
  rw [c,d,e]
  cases x (-4) <;> rfl

theorem warning (l : Bool) (v : Nat) : alarm.fires (base l v) ↔ v.testBit 0=true := by
  cases l <;> exact gate ..

theorem held (x : Nat) (cs : List Bool) (i t : Nat) (h : t<i) :
    run (build (tape (List.replicate i true++cs)) x) t 0=true := by
  induction t generalizing i x with
  | zero =>
    cases i with
    | zero => omega
    | succ i => rw [run,List.replicate_succ,List.cons_append,tape,Watched.Control.center,head]
  | succ t ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [List.replicate_succ,List.cons_append,tape,Nat.add_comm,run_add,run,run,
        Watched.Control.one _ _ _ (by simp)]
      exact ih _ _ (by omega)

theorem high (l : Bool) (v t : Nat) (h : v.testBit 0=false) (a : 0<t) (b : t<length l) :
    run (base l v) t 0=true := by
  have z (cs : List Nat) (m : Nat) (u : m<Watched.Control.focus cs) :
      run (Watched.Control.launch cs v) (m+1) 0=true := by
    rw [Watched.Control.launch,Watched.Control.expose,Watched.Control.op,
      List.cons_append,tape,Nat.add_comm,run_add,run,run,Watched.Control.one _ _ _ (fun _ => h)]
    exact held _ _ _ _ u
  cases t with
  | zero => omega
  | succ t =>
    cases l
    · exact z [3] t (by change t+1<4 at b;change t<3;omega)
    exact z [] t (by change t+1<6 at b;change t<5;omega)

theorem available {x : Row} (h : listening x) (n : Nat) (g : quiet x (n+1))
    (a : run x n 0=false) : awake (run x n) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨l,v,rfl⟩ := h
    have e : v.testBit 0=false := Bool.eq_false_iff.mpr fun b =>
      g 0 (by omega) ((warning ..).mpr b)
    by_cases z : n=0
    · exact ⟨l,v,by rw [z,run],e⟩
    have u : length l≤n := Nat.le_of_not_lt fun m =>
      Bool.false_ne_true (a.symm.trans (high l v n e (by omega) m))
    have p : 0<length l := by cases l <;> decide
    let y := base (!l) (pass l v)
    have k (j : Nat) : run y j=run (base l v) (length l+j) := by
      rw [run_add,(transfer l v e).eq]
    have f : run y (n-length l)=run (base l v) n := by
      rw [k,Nat.add_sub_of_le u]
    rw [←f]
    apply ih _ (by omega) ⟨_,_,rfl⟩
    · intro t ht
      rw [k]
      exact g _ (by omega)
    rw [f];exact a

theorem caught {x : Row} (a : awake x) :
    First x (length (x (-4))) ↔ intake x := by
  obtain ⟨l,v,rfl,h⟩ := a
  rw [(mark l v).2,intake,←scan _ _ h]
  have u := transfer l v h
  constructor
  · intro p
    rw [←warning (!l),←u.eq]
    exact p.1
  exact fun b => u.report ((warning ..).mpr b)

open Watched.Control (First)

theorem latency (b : Bool) : 0<length b ∧ length b≤6 := by cases b <;> decide

theorem interval {x : Row} (b : awake x) :
    quiet x (length (x (-4))) ∧ listening (run x (length (x (-4)))) := by
  obtain ⟨l,v,rfl,h⟩ := b
  rw [(mark l v).2]
  have u := transfer l v h
  exact ⟨u.silent,_,_,u.eq⟩

theorem continues {x : Row} (b : awake x) (n : ¬intake x) :
    awake (run x (length (x (-4)))) := by
  have s := interval b
  have h : ¬alarm.fires (run x (length (x (-4)))) := fun z =>
    n ((caught b).mp ⟨z,s.1⟩)
  obtain ⟨l,v,z⟩ := s.2
  rw [z,warning] at h
  exact ⟨l,v,z,Bool.eq_false_iff.mpr h⟩

theorem atFirst {x : Row} (a : listening x) (t : Nat)
    (g : quiet x t) (b : intake (run x t)) :
    First x (t+length (run x t (-4))) := by
  have s : quiet x (t+1) := by
    intro u l
    by_cases e : u=t
    · rw [e,Watched.alarm_iff];intro w
      exact Bool.false_ne_true (b.1.2.1.symm.trans w.2)
    exact g u (by omega)
  exact (⟨rfl,g⟩ : Gap x t (run x t)).completes
    ((caught (available a t s b.1.1)).mpr b)

theorem prompt {x : Row} (a : awake x) {n : Nat} (h : First x n) :
    ∃ t<n, intake (run x t) ∧ n=t+length (run x t (-4)) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    let m := length (x (-4))
    have p : 0<m := (latency _).1
    have q : m≤n := Nat.le_of_not_lt fun f => (interval a).1 n f h.1
    by_cases e : m=n
    · exact ⟨0,by omega,by rw [run,←caught a];change First x m;rw [e];exact h,by rw [run,Nat.zero_add];exact e.symm⟩
    have b : ¬intake x := fun k => h.2 m (by omega) ((caught a).mpr k).1
    have j : First (run x m) (n-m) := by
      constructor
      · rw [←run_add,Nat.add_sub_of_le q];exact h.1
      intro u l
      rw [←run_add];exact h.2 _ (by omega)
    obtain ⟨v,u,w,f⟩ := ih _ (by omega) (continues a b) j
    refine ⟨m+v,by omega,by rw [run_add];exact w,?_⟩
    rw [run_add];unfold m at *;omega

theorem firstProof {x : Row} (p : alarm.eventually x) : ∃ n, First x n := by
  obtain ⟨n,v⟩ := p
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : quiet x n
    · exact ⟨_,v,h⟩
    exact Classical.byContradiction fun c =>
      h (fun i l b => c (ih i l b))

theorem response {x : Row} (a : awake x) :
    alarm.eventually x ↔ ∃ t, enable (run x t) ∧ run x t 2=false := by
  constructor
  · intro h
    obtain ⟨_,g⟩ := firstProof h
    obtain ⟨t,_,z,_⟩ := prompt a g
    exact ⟨t,z⟩
  rintro ⟨t,g⟩
  by_cases s : quiet x t
  · obtain ⟨l,v,b,_⟩ := a
    exact ⟨_,(atFirst ⟨l,v,b⟩ t s g).1⟩
  exact Classical.byContradiction fun c => s (fun i _ h => c ⟨i,h⟩)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower
