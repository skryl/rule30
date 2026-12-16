import Rule30.DoubleRelayBobbinTrackQuietWindow

/-! Track words carry a residue modulo four even inside a generation.
The residue bounds the initial run of lows more tightly than an
unrestricted gap argument. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Tight
open HiddenTile.Ivy
open Fifo (Word line)
set_option Elab.async false

def Good : Nat → Word → Prop
  | d,[] => 5≤d ∧ d≤9 ∧ d%4=1
  | d,false::w => Good (d+1) w
  | d,true::w => 5≤d ∧ d≤12 ∧ Good ((d+1)%4) w

private def Full (u : Word) := ∀ d, Good d [] → Good d u

private theorem join {d : Nat} {u v : Word} (a : Good d u) (b : Full v) :
    Good d (u++v) := by
  induction u generalizing d with
  | nil => exact b _ a
  | cons x u ih =>
    cases x
    · exact ih a
    exact ⟨a.1,a.2.1,ih a.2.2⟩

private theorem add {u v : Word} (a : Full u) (b : Full v) : Full (u++v) :=
  fun d h => join (a d h) b

private theorem origin (w : Word) : Full (Weave.input w) := by
  induction w with
  | nil => exact fun _ e => e
  | cons x w ih =>
    rw [Weave.input,List.flatMap_cons]
    refine add ?_ ih
    intro d e
    cases x <;> simp [Weave.letter,Good] at * <;> omega

private theorem long {P : Word} (hP : P≠[]) : Full (Shape.long P) := by
  induction P with
  | nil => exact (hP rfl).elim
  | cons x u ih =>
    cases u with
    | nil =>
      intro d e
      cases x <;> simp [Shape.long,Shape.bit,Good] at * <;> omega
    | cons y v =>
      rw [Shape.long,List.flatMap_cons,List.append_assoc]
      refine add ?_ (ih (by simp))
      intro d e
      cases x <;> simp [Shape.bit,Good] at * <;> omega

private theorem arm {P : Word} (hP : P≠[]) (i : Fin (Shape.table P).size) :
    Full ((Shape.table P).rules i) := by
  have a : (Shape.table P).rules i ∈ Shape.appendants P := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [Shape.fixed] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  rcases a with g|g|g|g|g|g|g|g <;> rw [g]
  all_goals first | exact long hP | (intro d e; simp [Good] at *; omega)

variable {P : Word}

theorem legal (hP : P≠[]) (w : Word) (j : Nat) :
    ∃d, Good d (line (Shape.table P) (Weave.input w) j) ∧
      (line (Shape.table P) (Weave.input w) j ≠ [] → d%4=(j+1)%4) := by
  induction j with
  | zero => exact ⟨9,origin w 9 (by simp [Good]),fun _ => rfl⟩
  | succ j ih =>
    obtain ⟨d,e,f⟩ := ih
    rw [Fifo.tick]
    cases a : line (Shape.table P) (Weave.input w) j with
    | nil => exact ⟨9,by simp [Fifo.takeOne,Good]⟩
    | cons b u =>
      rw [a] at e f
      have l := f (by simp)
      cases b
      · exact ⟨d+1,e,fun _ => by omega⟩
      exact ⟨(d+1)%4,join e.2.2 (arm hP _),fun _ => by omega⟩

theorem bound {d : Nat} {u : Word} (g : Good d u) : d≤12 := by
  induction u generalizing d with
  | nil => exact Nat.le_trans g.2.1 (by decide)
  | cons x u ih =>
    cases x
    · exact Nat.le_of_succ_le (ih g)
    exact g.2.1

theorem forced {d r : Nat} {u : Word} (g : Good d u) (l : 13≤d+r)
    (h : 2^r ∣ number u) : d+u.length≤9 ∧ number u=0 := by
  induction u generalizing d r with
  | nil => exact ⟨g.2.1,rfl⟩
  | cons x u ih =>
    have a := bound g
    cases r with
    | zero => omega
    | succ r =>
      rw [Nat.pow_succ',number] at h
      cases x
      · simp only [Bool.toNat_false,Nat.zero_add] at h
        obtain ⟨b,c⟩ := ih (d:=d+1) (r:=r) g (by omega)
          (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) h)
        simp [number,c]
        omega
      have b := Nat.dvd_trans (Nat.dvd_mul_right 2 (2^r)) h
      rw [Bool.toNat_true] at b
      omega

private theorem expired {p : CTS.Program} {x : CTS.Config p} {t : Nat} (z : number x.tape=0)
    (b : x.tape.length≤t) : (iterateSource CTS.next x t).tape=[] := by
  induction t generalizing x with
  | zero => exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero b)
  | succ t ih =>
    rcases x with ⟨q,_|⟨a,u⟩⟩
    · exact Timing.sticky rfl _
    change number (a::u)=0 at z
    change (a::u).length≤t+1 at b
    cases a
    · exact ih (x:=CTS.next ⟨q,false::u⟩) (by
        change number u=0
        simp [number] at z
        omega) (by change u.length≤t;simpa using b)
    simp [number] at z

theorem six (hP : P≠[]) (w : Word) (j : Nat) (l : j%4=2)
    (h : 2^10 ∣ number (line (Shape.table P) (Weave.input w) j)) :
    CTS.halted (iterateSource CTS.next (boundary P w) (j+6)) := by
  obtain ⟨d,e,f⟩ := legal hP w j
  rw [Code.plus,CTS.halted]
  by_cases z : line (Shape.table P) (Weave.input w) j=[]
  · exact Timing.sticky z _
  have := f z
  obtain ⟨a,b⟩ := forced e (by omega) h
  exact expired b (by change (line (Shape.table P) (Weave.input w) j).length≤6; omega)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Tight
