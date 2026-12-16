import Rule30.ForwardLoomBobbinCloneClosure

/-! A directed coloring test for prefix-extending Bobbin routes.
Each crossing has two halves. The right half is the increment
queue of Clone. The left half is an unmatched input suffix, read
backwards through the same sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seal
open Action (act below)
open Clone (Node)
set_option Elab.async false

/-- Reconstruct the entering vector and descendants of a suffix
given its exit vector. Each sweep translates the cursor. -/
def back : Tape → Tape → Node
  | [],a => ([],a)
  | q::t,a =>
    let p := q-(Exact.sendFast 0 a).write
    let z := back t (Exact.sendFast p a).ones
    (p::z.1,z.2)

theorem back_eq (s a : Tape) : back (act a s) a=(s,below a s) := by
  induction s generalizing a with
  | nil => rfl
  | cons p s ih =>
    have f : (send p a).write-(send 0 a).write=p := by
      rw [Action.translate]
      exact (show ∀x y : Digit,x+y-y=x by decide) p _
    rw [act,back,Exact.sendFast.eq,f,Exact.sendFast.eq,ih,below]

/-- Three colors suffice. Every proposed color relation is
checked directly on both sides of each one-letter crossing. -/
def paint (s : Tape) : Tape :=
  match Clone.code s with
  | 43 | 104 | 120 | 131 | 220 | 222 | 324 | 333 => [0]
  | 401 | 443 | 444 | 1223 | 1320 | 1324 | 1421 | 2001 => [0]
  | 2002 | 2013 | 2024 | 2030 | 2044 | 2114 | 2140 | 2202 => [0]
  | 2240 | 2312 | 2323 | 2403 | 2413 | 2420 | 3020 | 3101 => [0]
  | 3303 | 3340 | 3434 | 4021 | 4022 | 4033 | 4300 | 4304 => [0]
  | 4344 | 4404 | 4420 | 4443 | 10014 | 10032 | 10033 | 10034 => [0]
  | 10043 | 10121 | 10143 | 10424 | 10434 | 20034 => [0]
  | 42 | 311 | 411 | 412 | 420 | 431 | 1031 | 1041 => [0,1]
  | 1043 | 1103 | 1104 | 1204 | 2004 | 2041 | 3104 | 3110 => [0,1]
  | 4110 | 4120 | 4200 | 4310 => [0,1]
  | 12 | 22 | 132 | 203 | 214 | 224 | 242 | 302 => [1]
  | 334 | 430 | 442 | 1013 | 1040 | 1142 | 1200 | 1310 => [1]
  | 1402 | 2022 | 2200 | 2220 | 2231 | 2402 | 3004 | 3033 => [1]
  | 3044 | 3122 | 3201 | 3232 | 3240 | 3241 | 3330 | 3403 => [1]
  | 3444 | 4010 | 4032 | 4044 | 4132 | 4202 | 4204 | 4211 => [1]
  | 4343 | 4430 | 4434 | 4440 | 10140 | 10211 | 10244 | 10320 => [1]
  | 10330 | 10340 | 10344 | 10430 | 10431 | 20043 => [1]
  | 10112 | 10203 | 10303 | 10304 | 10314 | 10401 | 10403 | 10442 => [2]
  | 10443 => [2]
  | _ => []

def fits (s q : Tape) := (paint q).all (fun r => (paint s).contains r)


def prev (q : Tape) : Tape :=
  match q.reverse with
  | [] => []
  | p::t => p::t.reverse

def Verdict (s : Tape) (v : Node) :=
  fits s v.1=true ∧ (v.2≠[] → fits (prev v.1) v.1=false)

/-- The state u represents a possible unmatched suffix of w.
Removing successive suffixes lands on a balanced prefix x. -/
def Bridge (u v : Node) :=
  ∀ s w : Tape, act w s=u.1 → w=below w s++u.2 →
    ∃ x : Tape, x.length≤w.length ∧ below x s=x ∧ Verdict (act x s) v

theorem fits.self (s : Tape) : fits s s=true := by
  apply List.all_eq_true.mpr
  intro r h
  simpa using h

theorem fits.chain {s t q : Tape} (a : fits s t=true) (b : fits t q=true) :
    fits s q=true := by
  apply List.all_eq_true.mpr
  intro r h
  apply List.all_eq_true.mp a
  simpa using List.all_eq_true.mp b r h

theorem prev_eq {p : Digit} {s q : Tape} (e : p::q=s++[p]) : prev q=s := by
  cases s with
  | nil =>
    rw [List.nil_append,List.cons.injEq] at e
    rw [e.2];rfl
  | cons r s =>
    rw [List.cons_append,List.cons.injEq] at e
    rw [e.2,prev,List.reverse_append,show [p].reverse=[p] from rfl,List.singleton_append]
    simp [e.1]

end Rule30.ForwardLoom.Bobbin.Fifo.Seal
