import Rule30.BobbinLogicBranchFeedback

/-! Four sweeps for an arbitrary two-bit to five-digit transfer. Each
input is a single optional high. A common controller observes first
1+a and then a+b and writes a single data high at the selected phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gate
open Action (act below)
open Branch (Table jump weight)
set_option Elab.async false

abbrev Goal := Bool → Bool → Digit

def bit (a : Bool) : Digit := if a then 1 else 0
def data (a b : Bool) : Tape :=
  [2] ++ (if b then [1] else []) ++ (if a then [3] else [])

def path (a b : Bool) : Tape := [4,1+bit a,bit a+bit b,3+(bit a+bit b)]
def endAt (b : Bool) (g : Digit) := g-(bit b+bit b)
def feed (a b : Bool) (g : Digit) : Tape := [1,bit a,3+(bit a+bit b),endAt b g]

def Drives (w : Tape) (f : Goal) :=
  ∀a b,act w (path a b)=feed a b (f a b)

theorem data.travel (a b : Bool) (g : Digit) :
    4::act (data a b) (feed a b g)=path a b++[endAt b g] ∧
    below (data a b) (feed a b g)=[g] := by
  decide +revert +kernel

theorem writeback {w : Tape} {f : Goal} (p : Drives w f) (a b : Bool) :
    turns ⟨4,w++data a b⟩ 4 =
      ⟨endAt b (f a b),below w (path a b)++[f a b]⟩ := by
  have h := data.travel a b (f a b)
  exact (Scale.joined (p a b) h.1).trans (by rw [h.2])

def control (f : Goal) : Table
  | [4],_ => 3
  | [4,i],j =>
    let a := decide (i=2)
    let b := decide (j≠bit a)
    endAt b (f a b)-(3+j)
  | _,_ => 0

theorem last (w p : Tape) (i : Digit) :
    act w (p++[i])=act w p++[i+jump (below w p)] := by
  rw [Action.last,Action.shift,Affine.endAt]
  change act w p++[i+(0+jump (below w p))]=_
  rw [(show ∀x : Digit,0+x=x by decide)]

theorem steers {w : Tape} {f : Goal} (d : jump w=2) (m : weight w=4)
    (h : Branch.Reads 3 (control f) w) : Drives w f := by
  have r : jump (below w [4])=4 := by
    have e := (Branch.total w).trans m
    have z (j : Digit) (l : j≠4) : Branch.shifts (Branch.sec w) j=0 :=
      h [] (by decide) j l
    rw [Branch.sum,z 0 (by decide),z 1 (by decide),z 2 (by decide),z 3 (by decide)] at e
    exact (show ∀x : Digit,0+0+0+0+x=4 → x=4 by decide) _ e
  intro a b
  have x : jump (below w [4,1+bit a])=3 :=
    h [4] (by decide) _ ((show ∀a,1+bit a≠4 by decide) a)
  have q : jump (below w [4,1+bit a,bit a+bit b])=endAt b (f a b)-(3+(bit a+bit b)) := by
    refine (h [4,1+bit a] (by simp) _ ((show ∀a b,bit a+bit b≠4 by decide) a b)).trans ?_
    cases a <;> cases b <;> rfl
  change act w ((([]++[4])++[1+bit a])++[bit a+bit b]++[3+(bit a+bit b)])=_
  rw [last,last,last,last]
  simp only [List.nil_append,List.cons_append,q,x,r]
  change []++[4+jump w]++[1+bit a+4]++[bit a+bit b+3]++
    [3+(bit a+bit b)+(endAt b (f a b)-(3+(bit a+bit b)))]=_
  rw [d,(show ∀x y : Digit,x+(y-x)=y by decide),
    (show ∀x : Digit,1+x+4=x by decide),(show ∀x : Digit,x+3=3+x by decide)]
  rfl

theorem existsGate (f : Goal) : ∃w,Drives w f := by
  obtain ⟨w,d,m,h⟩ := Branch.table 3 2 4 (control f)
  exact ⟨w,steers d m h⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Gate
