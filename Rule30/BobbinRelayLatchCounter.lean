import Rule30.BobbinRelayLatchSwitch
import Rule30.TwoReachFirst

/-!
Two adjacent X values share one western program. Only the two
literal AND operands choose between them. The X comparison at
their separating threshold is replaced everywhere by the live bit.
Each batch asks only about the first HALT. Once those batches end,
no further operand or program tests occur.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Latch.Counter
open Two
open Two.Paths (Path Atom beginAt read)
open Two.Ray (Table State)
open Two.Reach
open HiddenTile.Holly.Home
set_option Elab.async false

variable {m h j : Nat} {s : Script} {b p q : Bool}

def select (a : State m) (b : Bool) : State m := ⟨a.pc,a.x+b.toNat,a.y⟩

def query (t : Table m) (a : State m) (u : Atom m) : Guard :=
  match u with
  | .first d e => if (a.x:Int)+d=0 then fun b => b==e else fun _ => read t a.x a.y u
  | _ => fun _ => read t a.x a.y u

def path (t : Table m) (a : State m) (w : Path m) :=
  (Paths.draft (beginAt a.pc) w).map (query t a)
def batch (t : Table m) (a : State m) (j : Nat) : Batch :=
  (First.batch a.pc j).map (path t a)
def rounds (t : Table m) (a : State m) (h : Nat) :=
  (List.range (h+1)).map (batch t a)
def plan (t : Table m) (a : State m) (h : Nat) := eternal (rounds t a h) []

theorem literal (t : Table m) (a : State m) (u : Atom m) (b : Bool) :
    query t a u b=read t (select a b).x a.y u := by
  cases u with
  | first d e =>
    simp only [query]
    split <;> cases b <;> cases e <;> simp [Paths.read,select] <;> omega
  | _ => rfl

theorem check (t : Table m) (a : State m) (b : Bool) (w : Path m) :
    passed b (path t a w)=Paths.valid t (select a b) w := by
  simp only [passed,path,List.all_map,Function.comp_def,literal,Paths.valid,Paths.check]
  rfl

theorem exact (t : Table m) (a : State m) (b : Bool) (h j : Nat) :
    accept b (plan t a h j)=true ↔ j≤h ∧ First.atStep t (select a b) j := by
  by_cases l : j≤h
  · have a' : plan t a h j=batch t a j := by
      simp [plan,eternal,rounds,List.getElem?_eq_getElem (by simp;omega :
        j<((List.range (h+1)).map (batch t a)).length),l]
    rw [a',accept,batch,List.any_map,←First.batch_eval]
    simp only [l,true_and,List.any_eq_true,Function.comp_apply,check]
    apply exists_congr
    intro w
    apply and_congr_right
    intro g
    rw [First.verdict,(First.member g).2.2,Bool.true_and]
  have a' : plan t a h j=[] := by
    rw [plan,eternal,List.getElem?_eq_none (by simp [rounds];omega)];rfl
  simp [a',accept,l]

theorem latched (s : Script) (b : Bool) (n : Nat) :
    hit s b n=true ↔ ∃j,j<n ∧ accept b (s j)=true := by
  induction n with
  | zero => simp [hit]
  | succ n ih =>
    rw [hit,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,l,e⟩|e)
      · exact ⟨j,by omega,e⟩
      exact ⟨n,by omega,e⟩
    rintro ⟨j,l,e⟩
    by_cases u : j=n
    · exact .inr (u ▸ e)
    exact .inl ⟨j,by omega,e⟩

theorem first (t : Table m) (a : State m) (h : Nat) :
    (∃j,j≤h ∧ First.atStep t a j) ↔ stopped t (iterateSource (Two.step t) a h) := by
  constructor
  · rintro ⟨j,l,g,_⟩
    exact (Paths.by_horizon t a h).mpr ⟨j,l,g⟩
  intro g
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases f : ∀j,j<h → ¬stopped t (iterateSource (Two.step t) a j)
    · exact ⟨h,Nat.le_refl _,g,f⟩
    apply Classical.byContradiction
    intro u
    apply f
    intro j l e
    obtain ⟨k,r,v⟩ := ih j l e
    exact u ⟨k,by omega,v⟩

theorem stored (t : Table m) (a : State m) (b : Bool) (h : Nat) (l : h≤j) :
    hit (plan t a h) b (j+1)=true ↔ Relay.Counter.exhausted t (select a b) h := by
  rw [latched,Relay.Counter.exhausted,Relay.Counter.tape,Fifo.Return.Stack.bounded,←first]
  simp only [exact]
  constructor
  · rintro ⟨i,_,e⟩
    exact ⟨i,e⟩
  rintro ⟨i,c,v⟩
  exact ⟨i,by omega,c,v⟩

theorem echoes (t : Table m) (a : State m) (h : Nat) (l : h≤j) :
    detector.fires (run (board (plan t a h) p q) (5525+stamp (plan t a h) j)) ↔
      Relay.Counter.exhausted t (select a (p && q)) h := by
  rw [run_add,←stored _ _ _ _ l]
  have g := active (plan t a h) p q
  rw [g.detect,stamp]
  constructor
  · rintro ⟨k,e,v⟩
    have eq : k=elapsed (plan t a h) (j+1)+1 := by unfold anchor period at e;omega
    rw [eq,after,atStage] at v
    cases z : hit (plan t a h) (p && q) (j+1) with
    | true => rfl
    | false =>
      rw [z] at v
      generalize (p && q)=c at v
      cases c <;> contradiction
  intro e
  exact ⟨_,rfl,by rw [after,atStage,e];rfl⟩

theorem criterion (t : Table m) (a : State m) (h : Nat) :
    detector.eventually (board (plan t a h) p q) ↔ Relay.Counter.exhausted t (select a (p && q)) h := by
  constructor
  · rintro ⟨u,g⟩
    obtain ⟨_,_,j,_,v⟩ := (allTicks _ _ _ _).2.mp g
    exact (stored t a _ h (Nat.le_max_left h j)).mp (persistent v (by omega))
  exact fun e => ⟨_,(echoes t a h (Nat.le_refl _)).mpr e⟩

theorem installation (t : Table m) (a : State m) (h : Nat) :
    ∃e : Encoding, (∀p q,e.row [p,q]=board (plan t a h) p q) ∧
      ∀p q,detector.eventually (e.row [p,q]) ↔ Relay.Counter.exhausted t (select a (p && q)) h := by
  obtain ⟨e,g⟩ := physical (rounds t a h) []
  refine ⟨e,g,fun p q => ?_⟩
  rw [g]
  exact criterion t a h

end Rule30.ForwardLoom.Bobbin.Relay.Latch.Counter
