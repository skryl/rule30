import Rule30.DoubleTapeThreeEnd

/-! A finite script ends with the two delimiter keys.
Only the first 8n+1 cards use the recursive inverse. The fixed
last card sends the marker away instead of loading another word. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Finish
open Ruler
set_option Elab.async false

variable {x y : Row} {s : Script} {q z : State} {k : Key} {i t n : Nat}

open Routing.Op
variable {p : Program}

def load (s : Script) (i : Nat) : Nat → Row
  | 0 => last
  | m+1 => make (s i) (load s (i+1) m)

theorem match_prefix (e : s (i+n)=1) :
    Pins (load s i n) (404*(n+1)) (build s i (n+1)) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at e
    rw [load,build,e]
    intro j lo hi
    have h : Down (shift (make 1 (fun _ => false)) 2) (make 1 (fun _ => false)) := by
      intro a ha
      rw [shift,shift,show a+ -2+2=a by omega]
    have f := h.drive (j-2) (by omega) (by omega)
    rw [shift,show j-2+2=j by omega] at f
    exact f.symm
  | succ n ih =>
    rw [load,build,Nat.mul_succ 404 (n+1),Nat.add_comm (404*(n+1)) 404]
    exact make.pins _ (ih (i:=i+1) (by rwa [show i+1+n=i+(n+1) by omega]))

theorem consume (d : Down x (load s i n)) (m : Mode x q) :
    Down (run x (404*n)) last ∧ ∃ q, Mode (run x (404*n)) q := by
  induction n generalizing i x q with
  | zero => exact ⟨d,q,m⟩
  | succ n ih =>
    rw [load] at d
    obtain ⟨a,b⟩ := d.send m
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    exact ih a b

theorem cover (stop : s n=1) (d : Down x (load s 0 n)) (m : Mode x q) :
    ∃ y, Live y s 0 q ∧ ∀ j : Int, -406-404*n≤j → x j=y j := by
  let y : Row := fun j => if j< -2 then tape s 0 (j+2) else x j
  refine ⟨y,⟨?_,m.copy (fun _ _ => if_neg (by omega))⟩,?_⟩
  · intro j hi
    rw [shift,show y (j+ -2)=tape s 0 (j+ -2+2) from if_pos (by omega),
      show j+ -2+2=j by omega]
  intro j lo
  unfold y
  split
  · have e : s (0+n)=1 := by
      rw [Nat.zero_add]
      exact stop
    have a := d (j+2) (by omega)
    rw [shift,show j+2+ -2=j by omega] at a
    exact a.trans ((match_prefix e (j+2) (by omega) (by omega)).trans
      (tape.prefix s 0 (n+1) _ (by omega) (by omega)).symm)
  rfl

theorem extend (d : Down x (load (Sync.stream p) 0 (8*n+1))) (m : Mode x q) :
    ∃ y, Live y (Sync.stream p) 0 q ∧ ∀ j : Int, -810-3232*n≤j → x j=y j := by
  have b := ((Sync.delimiter p (8*n)).mpr (by omega)).2
  obtain ⟨y,v,e⟩ := cover b d m
  exact ⟨y,v,fun _ _ => e _ (by omega)⟩

theorem sample (d : Down x (load (Sync.stream p) 0 (8*n+1))) (m : Mode x q) (u : i≤n) :
    Mode (run x (3232*i)) (eval p q i) := by
  obtain ⟨y,a,e⟩ := extend d m
  have w := (a.advance (8*i)).2
  rw [Sync.state_eq,show 404*(8*i)=3232*i by omega] at w
  apply w.copy
  intro j hi
  have v := Ruler.same e (3232*i) (j-↑(3232*i:Nat)) (by omega)
  rwa [frame,frame,Int.sub_add_cancel] at v

theorem continued (d : Down x (load (Sync.stream p) 0 (8*n+1))) (m : Mode x q)
    (z : State) (t : Nat) :
    (bell z).fires (run x t) ↔ ∃ j, j≤n ∧ t=3232*j ∧ eval p q j=z := by
  by_cases late : 404*(8*n+1)≤t
  · obtain ⟨a,v,f⟩ := consume d m
    have b : ¬Drive (run x t) 0 := by
      rw [show t=404*(8*n+1)+(t-404*(8*n+1)) by omega,run_add]
      exact silent a f _
    rw [bell.hit,alarm.hit]
    exact ⟨fun g => False.elim (b g.2.1),fun ⟨j,u,v,_⟩ => by omega⟩
  obtain ⟨y,a,e⟩ := extend d m
  have same (i : Int) (lo : -407≤i) : run x t i=run y t i := by
    have v := Ruler.same e t (i-↑t) (by omega)
    rwa [frame,frame,Int.sub_add_cancel] at v
  have g : (bell z).fires (run x t) ↔ (bell z).fires (run y t) := by
    constructor
    · intro f i
      rw [←same _ (by change -407≤ -407+(i.val:Int);omega),f i]
    intro f i
    rw [same _ (by change -407≤ -407+(i.val:Int);omega),f i]
  rw [g,Sync.exact_time a]
  exact ⟨fun ⟨j,h,u⟩ => ⟨j,by omega,h,u⟩,fun ⟨j,_,h,u⟩ => ⟨j,h,u⟩⟩

def mount (s : Script) (q : State) (n : Nat) : Row :=
  fun j => if j< -2 then load s 0 n (j+2) else select (seed 2) q j

theorem mounted (s : Script) (q : State) (n : Nat) :
    Down (mount s q n) (load s 0 n) ∧ Mode (mount s q n) q := by
  refine ⟨?_,((seed_ready 2).select q).copy (fun _ _ => if_neg (by omega))⟩
  intro j hi
  rw [shift,mount,if_pos (by omega),show j+ -2+2=j by omega]

def row (p : Program) (q : State) (n : Nat) := mount (Sync.stream p) q (8*n+1)

theorem ready (p : Program) (q : State) (n : Nat) :
    Down (row p q n) (load (Sync.stream p) 0 (8*n+1)) ∧ Mode (row p q n) q :=
  mounted _ _ _

theorem exact_time (p : Program) (q z : State) (n t : Nat) :
    (bell z).fires (run (row p q n) t) ↔
      ∃ j, j≤n ∧ t=3232*j ∧ eval p q j=z :=
  continued (ready p q n).1 (ready p q n).2 z t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Finish
