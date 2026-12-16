import Rule30.ForwardLoomBobbinEvaluation

/-! Put two guard generations after each data phase. A leading
one of residue zero then writes P. On the next sweep the fresh
leading high is read in phase zero or one, and writes P or Y.
The two guard phases 4 and 3 restore residue zero in either case. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word)

def spread : Word → Word
  | [] => []
  | b::u => b::false::false::spread u

def sample : Word → Word
  | b::_::_::u => b::sample u
  | _ => []

theorem spread.join (u v : Word) : spread (u++v)=spread u++spread v := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,spread,ih,spread];rfl

theorem spread.length (u : Word) : (spread u).length=3*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [spread,ih,Nat.mul_succ]

theorem sample.ok (u : Word) : sample (spread u)=u := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [spread,sample,ih]

def guarded : List Gate → List Gate
  | [] => []
  | g::gs => (fun v=>g (sample v))::(fun _=>false)::(fun _=>false)::guarded gs

theorem guarded.answersEq (u : Word) (gs : List Gate) :
    answers (spread u) (guarded gs)=spread (answers u gs) := by
  induction gs generalizing u with
  | nil => rfl
  | cons g gs ih =>
    rw [guarded,answers,sample.ok,answers,answers,answers,spread,
        show spread u++[g u]++[false]++[false]=spread (u++[g u]) by
          rw [spread.join,List.append_assoc,List.append_assoc];rfl,ih]

def signals : Word → Tape
  | [] => []
  | b::u => value b::4::3::signals u

def offsets : Nat → Tape
  | 0 => []
  | n+1 => 0::4::3::offsets n

def plus (us : Tape) (xs : Tape) := List.zipWith (·+·) us xs

theorem encoded (u : Word) :
    plus (offsets u.length) (digits (spread u))=signals u := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [signals,←ih]
    cases b <;> rfl

theorem signals.length (u : Word) : (signals u).length=3*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [signals,ih,Nat.mul_succ]

theorem offsets.length (n : Nat) : (offsets n).length=3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [offsets,ih,Nat.mul_succ]

def normal (i k : Nat) : Tape → Tape
  | [] => []
  | p::ps => controlled i (ps.length+k) (fun _=>0-p)++normal (i+1) k ps

theorem normal.apply (i k : Nat) (z u : Word) (ps xs : Tape)
    (l : z.length=i) (g : u.length=ps.length) (m : xs.length=k) :
    act (normal i k ps) (digits z++(plus ps (digits u)++xs))=
      digits z++(digits u++xs) := by
  induction ps generalizing i z u with
  | nil =>
    have h := List.eq_nil_of_length_eq_zero g
    rw [h,normal,none];rfl
  | cons p ps ih =>
    cases u with
    | nil => contradiction
    | cons b u =>
      have d : u.length=ps.length := by simpa using g
      have f : (plus ps (digits u)).length=ps.length := by simp [plus,digits,d]
      have a : ∀p r : Digit,p+r+(0-p)=r := by decide
      have q := ih (i+1) (z++[b]) u (by simp [l]) d
      rw [digits.join,List.append_assoc,List.append_assoc] at q
      rw [normal,append]
      change act _ (act _ (digits z++(p+value b)::(plus ps (digits u)++xs)))=_
      rw [controlled.run _ _ _ _ _ _ l (by simp [m,f]),a]
      exact q

def signalPlan (u : Word) (gs : List Gate) :=
  let n := u.length+gs.length
  let k := 3*n+1
  (a++inv k a) ++ normal 0 0 (0::offsets n) ++
    packet (spread u) (guarded gs) ++ inv k (normal 0 1 (offsets n))

theorem first (u : Word) (gs : List Gate) : ∃xs,signalPlan u gs=0::xs := ⟨_,rfl⟩

theorem signalTrace (u : Word) (gs : List Gate) :
    ∃p,act (signalPlan u gs) (0::signals (result u gs))=signals (result u gs)++[p] := by
  obtain ⟨p,t⟩ := trace (spread u) (guarded gs)
  rw [guarded.answersEq,←spread.join,←result] at t
  let n := u.length+gs.length
  have r : (result u gs).length=n := by rw [result,List.length_append,answers.length]
  have f := normal.apply 0 0 [] (false::spread (result u gs)) (0::offsets n) []
    rfl (by rw [List.length_cons,spread.length,List.length_cons,offsets.length,r]) rfl
  have g := normal.apply 0 1 [] (spread (result u gs)) (offsets n) [p]
    rfl (by rw [spread.length,offsets.length,r]) rfl
  have e : plus (offsets n) (digits (spread (result u gs)))=signals (result u gs) :=
    by rw [←r,encoded]
  simp only [show digits []=[] from rfl,List.nil_append,List.append_nil] at f g
  rw [show plus (0::offsets n) (digits (false::spread (result u gs)))=
      0::plus (offsets n) (digits (spread (result u gs))) from rfl,e] at f
  rw [e] at g
  refine ⟨p,?_⟩
  unfold signalPlan
  dsimp only
  rw [append,append,append,(inverse a _ _ (by rw [List.length_cons,signals.length,r])).1,f]
  change act _ (act _ (0::digits (spread (result u gs))))=_
  rw [t,←g,←append]
  exact (inverse _ _ _ (by rw [List.length_append,signals.length,r];rfl)).1

end Rule30.ForwardLoom.Bobbin.Fifo.Action
