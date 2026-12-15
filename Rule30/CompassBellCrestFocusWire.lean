import Rule30.CompassBellCrestFocusControl

/-!
The entire thirteen-tick trajectory of the head bit at single
sites. Each step goes to an adjacent site. The same path carries
either value assigned at the command boundary in a diagnostic run.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire
open Packet

def index : Nat → Nat
  | 0 | 2 | 4 => 3
  | 1 => 4
  | 3 | 5 => 2
  | 7 | 9 | 11 => 0
  | _ => 1

def site (t : Nat) : Int := 1+↑(index t)

def code (t : Nat) (v : Bool) :=
  if t=0 ∨ t=2 ∨ t=4 ∨ t=7 ∨ t=9 ∨ t=12 then !v else v

def read (x : Row) (t : Nat) := code t (x (site t))
def set (x : Row) (t : Nat) (v : Bool) := trial x (site t) (code t v)
def probe (x : Row) (v : Bool) := set x 0 v

variable {s : CTS.Config model.prog} {x : Row} {t : Nat} {v : Bool}

theorem start (p : sim.Rel s x) (v : Bool) : Blind.Start (probe x v) 0 := by
  obtain ⟨z,u,r,q⟩ := commandPrefix p
  change Blind.Start (trial x 4 (!v)) 0
  refine ⟨lowerTrial p _,if v then (20,11) else (28,99),?_,?_⟩
  · cases v <;> decide
  cases v <;> simp [Blind.read,trial,z,u,r,q,Blind.bits] <;> decide +kernel

theorem begins (p : sim.Rel s x) (v : Bool) : Blind.Track (probe x v) 0 v 0 := by
  obtain ⟨z,u,r,q⟩ := commandPrefix p
  refine ⟨if v then (if x 6 then 52 else 20) else (if x 6 then 60 else 28),?_,?_⟩
  · cases v <;> cases x 6 <;> decide
  intro i l
  change _=trial x 4 (!v) _
  have tab : ∀ b c : Bool,∀ k : Fin 6,
      (if b then (if c then 52 else 20) else (if c then 60 else 28) : Nat).testBit k.val=
        (match k.val with | 0 | 1 => false | 2 | 4 => true | 3 => !b | _ => c) :=
    by decide +kernel
  have w := tab v (x 6) ⟨_,l⟩
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;> rw [w] <;> simp [trial,z,u,r,q]

theorem tracks (p : sim.Rel s x) (v : Bool) (r : t≤11) :
    Blind.Track (run (probe x v) t) 0 v t := by
  induction t with
  | zero => exact begins p v
  | succ t ih =>
    obtain ⟨_,w⟩ := Blind.stateAt (start p v)
      ((start p v).extend (j:=0) (fun i a => by omega) (t:=t) (by omega))
    exact (ih (by omega)).next w.1 r

theorem turn (p : sim.Rel s x) (v : Bool) :
    run (probe x v) 1 4=false ∧ run (probe x v) 1 5=v := by
  obtain ⟨_,_,r,q⟩ := commandPrefix p
  change Rule30.step (trial x 4 (!v)) 4=false ∧ Rule30.step (trial x 4 (!v)) 5=v
  simp [Rule30.step,trial,r,q,localRule]

theorem arrival (p : sim.Rel s x) (v : Bool) :
    run (probe x v) 10 2=v ∧ run (probe x v) 11 1=v ∧ (!run (probe x v) 12 2)=v := by
  have a := start p v
  have q : Blind.Quiet (probe x v) 0 (13*0) := fun i l => by omega
  have w : hit (run (probe x v) 11) 0 ↔ v=true :=
    (Canal.atZero _).symm.trans (control p v)
  have f : run (probe x v) 10 2=v := Bool.eq_iff_iff.mpr ((a.test q).symm.trans w)
  rw [hit,(a.contact q).2.2,eq_self_iff_true,true_and] at w
  have g : run (probe x v) 11 1=v := Bool.eq_iff_iff.mpr w
  refine ⟨f,g,?_⟩
  obtain ⟨z,b,e⟩ := tracks p v (t:=11) (by decide)
  have tab : ∀ d : Bool,∀ n∈Blind.route d 11,n.testBit 1=true := by decide +kernel
  have u : run (probe x v) 11 2=true := (e 1 (by decide)).symm.trans (tab _ _ b)
  rw [run,Rule30.step,show (2:Int)-1=1 by decide,g,u]
  simp [localRule]

theorem path : ∀ i : Fin 10, index i.val<6 ∧ ∀ v : Bool,
    ∀ z∈Blind.route v i.val,i.val=1 ∨ code i.val (z.testBit (index i.val))=v :=
  by decide +kernel

theorem stream (p : sim.Rel s x) (v : Bool) (r : t<13) :
    read (run (probe x v) t) t=v := by
  by_cases u : t<10
  · obtain ⟨z,q,f⟩ := tracks p v (t:=t) (by omega)
    have h := path ⟨_,u⟩
    rcases h.2 v z q with a|a
    · change t=1 at a
      rw [a]
      exact (turn p v).2
    rw [read,site]
    rw [f _ h.1] at a
    exact a
  rcases (show t=10 ∨ t=11 ∨ t=12 by omega) with rfl|rfl|rfl
  · exact (arrival p v).1
  · exact (arrival p v).2.1
  exact (arrival p v).2.2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Series.Wire
