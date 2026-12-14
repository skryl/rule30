import Rule30.RecurrentRelay

/-!
Each physical instruction starts with two data cells and a second
selector. The first selector comes from the preceding low result.
Both passes use the same rays. After the last instruction the final
low result continues through fresh gates indefinitely.
-/
namespace Rule30.Recurrent.Dual
open Rule30.Packet Routing Routing.Op Line

abbrev Delays := Nat → Nat

def elapsed (d : Delays) (n : Nat) := 96+8*d n

def count (d : Delays) : Nat → Nat
  | 0 => 0
  | n+1 => count d n + elapsed d n

def compile (d : Delays) : Nat → List Command → Row
  | _, [] => ground
  | n, p::ps => instructions p (Line.clock (8*d n) (compile d (n+1) ps))

def input (d : Delays) (ps : List Command) (a b : Bool) : Row := fun i =>
  if i < 0 then Line.clock 32 (compile d 0 ps) i else source a b i

def origin (d : Delays) (ps : List Command) (a b : Bool) := frame (input d ps a b) 32
def visit (d : Delays) (ps : List Command) (a b : Bool) (i : Nat) :=
  frame (origin d ps a b) (count d i)

def act (p : Option Command) (g : Bool) :=
  match p with
  | some w => (write2 w g).1
  | Option.none => g

def control (a b : Bool) (ps : List Command) : Nat → Bool
  | 0 => !(a && b)
  | n+1 => act ps[n]? (control a b ps n)

def Active (d : Delays) (ps : List Command) (n : Nat) (x : Row) (g : Bool) :=
  At x (compile d n (ps.drop n)) (signal g)

theorem compiler (d : Delays) (n : Nat) (ps : List Command) :
    ∃ k, Tail (compile d n ps) k := by
  induction ps generalizing n with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons p ps ih =>
    obtain ⟨k,h⟩ := ih (n+1)
    exact ⟨_,tail (clock_tail h (8*d n)) p⟩

theorem left (d : Delays) (ps : List Command) :
    ∃ k : Nat, ∀ a b i, i < -12238*(k:Int) → input d ps a b i = ground i := by
  obtain ⟨k,h⟩ := compiler d 0 ps
  refine ⟨k+32,?_⟩
  intro a b i hi
  rw [input,if_pos (by omega)]
  exact clock_tail h 32 i hi

theorem right (d : Delays) (ps : List Command) (a b : Bool)
    (i : Int) (hi : 256 ≤ i) : input d ps a b i = false := by
  rw [input,if_neg (by omega)]
  exact seed_right _ _ _ hi

theorem raw (d : Delays) (ps : List Command) (a b : Bool) :
    input d ps a b 21 = a ∧ input d ps a b 32 = b := by
  simp only [input,if_neg (show ¬(21:Int)<0 by decide),if_neg (show ¬(32:Int)<0 by decide)]
  exact Line.sites _ _

theorem apart (d : Delays) (ps : List Command) (a b : Bool) (i : Int)
    (u : i ≠ 21) (v : i ≠ 32) : input d ps a b i = input d ps false false i := by
  simp only [input,other a b i u v]

theorem prepare (d : Delays) (ps : List Command) (a b : Bool) :
    Active d ps 0 (origin d ps a b) (!(a && b)) := by
  have l : LeftEq (input d ps a b) (Line.clock 32 (compile d 0 ps)) :=
    fun i hi => if_pos hi
  have p : Has (input d ps a b) 0 256 (initial a b) := by
    intro i hi
    rw [input,if_neg (by omega)]
    exact seed_word _ _ _ hi
  rw [Active,List.drop_zero,signal,Bool.not_not]
  exact load_segment l p (by decide) (nand_ok a b)

theorem blank (d : Delays) (ps : List Command) (a b : Bool) :
    Blank (origin d ps a b) := by
  intro i hi
  have u := Cascade.ahead (input d ps a b) 255
    (fun j hj => right _ _ _ _ _ (by omega)) 416 (863-i) (by omega)
  unfold Cascade.frame at u
  rw [show 255+↑(416:Nat)-(863-i)=i-6*↑(32:Nat) by omega] at u
  exact u

theorem cast (p : Option Command) (g e : Bool) : act p (g ^^ e) = (act p g ^^ e) := by
  cases p with
  | none => rfl
  | some p => obtain ⟨a,b,c⟩ := p; decide +revert +kernel

variable {x : Row} {d : Delays} {ps : List Command} {n : Nat} {p : Command} {g : Bool}

theorem Active.setup (r : Active d ps n x g) (eq : ps[n]? = some p) :
    Setup x (Line.clock (8*d n) (compile d (n+1) (ps.drop (n+1)))) p g := by
  rw [Active] at r
  rw [← List.tail_drop]
  have a : (ps.drop n).head? = some p := by rwa [List.head?_drop]
  cases z : ps.drop n with
  | nil => rw [z] at a; contradiction
  | cons q qs =>
    rw [z] at a r
    have : q=p := by simpa using a
    subst q
    exact r

theorem Active.next (r : Active d ps n x g) :
    Active d ps (n+1) (frame x (elapsed d n)) (act ps[n]? g) := by
  cases q : ps[n]? with
  | some p =>
    rw [elapsed,frame_add]
    exact Line.skip (r.setup q).send
  | none =>
    have a : (ps.drop n).head? = Option.none := by rwa [List.head?_drop]
    have b : ps.drop n = [] := by simpa using a
    rw [Active,b,compile] at r
    rw [Active,← List.tail_drop,b,List.tail_nil,compile,act]
    have c : At x (Line.clock (8*(12+d n)) ground) (signal g) :=
      ⟨r.base.trans (fixed_clock _),r.data⟩
    rw [show elapsed d n = 8*(12+d n) by unfold elapsed;omega]
    exact Line.skip c

theorem active (d : Delays) (ps : List Command) (a b : Bool) (n : Nat) :
    Active d ps n (visit d ps a b n) (control a b ps n) := by
  induction n with
  | zero =>
    rw [visit,count,frame_zero,control]
    exact prepare _ _ _ _
  | succ n ih =>
    rw [visit,count,frame_add,control]
    exact ih.next

theorem output (d : Delays) (ps : List Command) (a b : Bool) (n : Nat) :
    gate (visit d ps a b n) 0 = control a b ps n :=
  (active d ps a b n).output.2

theorem passes (d : Delays) (ps : List Command) (a b : Bool) (n : Nat)
    (eq : ps[n]? = some p) :
    let z := visit d ps a b n
    let g := gate z 0
    (z (-9),z (-5),z (-3)) = p ∧
    (run z 58 49,run z 58 53) = write1 p g ∧
    (run z 59 50,run z 59 54) = write2 p g ∧
    run z 59 50 = gate (visit d ps a b (n+1)) 0 := by
  dsimp only
  rw [output,output,control,eq]
  have r := (active d ps a b n).setup eq
  have s := r.firstWrite false
  rw [unmarked,Bool.xor_false,read,read,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq,Prod.mk.injEq] at s
  have t := r.secondWrite false false false false
  simp only [after_step,Bool.xor_false] at t
  refine ⟨?_,?_,?_,?_⟩
  · rw [r.fields.1,r.fields.2.1,r.fields.2.2,select]
  · rw [s.1.1,s.2.1]
  · rw [t]
  · have z := congrArg Prod.fst t
    dsimp only at z
    rw [z,act]

end Rule30.Recurrent.Dual
