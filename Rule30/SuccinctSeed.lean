import Rule30.SuccinctWord

/-! One finite program per input and one pair of periods per machine.
The program is evaluated only for the initial row. The ordinary and
compact forms agree at every site and time, including all ticks before
a possible halt. As for Encoding, an application must supply an
effective input compiler. -/
namespace Rule30.Succinct
set_option Elab.async false

structure Seed where
  start : Int
  body : Word

def Seed.row (s : Seed) (left right : Period) : Row := fun i =>
  if i<s.start then left.read (s.start-i-1).toNat
  else
    let j := (i-s.start).toNat
    if j<s.body.width then s.body.bit j else right.read (j-s.body.width)

def blank : Period := ⟨[false],by decide⟩

theorem blank_read (j : Nat) : blank.read j=false := by
  simp [Period.read,blank]

namespace Seed
variable (s : Seed) (left right : Period)

theorem before (j : Nat) :
    s.row left right (s.start-1-↑j)=left.read j := by
  rw [row,if_pos (by omega),show (s.start-(s.start-1-↑j)-1).toNat=j by omega]

theorem inside (j : Nat) (h : j<s.body.width) :
    s.row left right (s.start+↑j)=s.body.bit j := by
  rw [row,if_neg (by omega),show (s.start+↑j-s.start).toNat=j by omega]
  exact if_pos h

theorem after (j : Nat) :
    s.row left right (s.start+↑s.body.width+↑j)=right.read j := by
  simp only [row,if_neg (show ¬s.start+↑s.body.width+↑j<s.start by omega),
    show (s.start+↑s.body.width+↑j-s.start).toNat=s.body.width+j by omega]
  rw [if_neg (by omega),Nat.add_sub_cancel_left]

theorem tail (j : Nat) : s.row left blank (s.start+↑j)=s.body.bit j := by
  by_cases h : j<s.body.width
  · exact s.inside left blank j h
  rw [Word.outside _ _ (by omega),show s.start+↑j=s.start+↑s.body.width+↑(j-s.body.width:Nat) by omega,
    after,blank_read]

end Seed

structure Loader where
  left : Period
  right : Period
  compile : List Bool → Seed

namespace Loader
variable (m : Loader)

def install (v : List Bool) : Row := (m.compile v).row m.left m.right

def explicit : Encoding where
  left := m.left
  right := m.right
  start v := (m.compile v).start
  data v := (m.compile v).body.expand

theorem equal (v : List Bool) : m.install v=m.explicit.row v := by
  funext i
  simp only [install,Seed.row,Encoding.row,explicit]
  split
  · rfl
  let j := (i-(m.compile v).start).toNat
  by_cases h : j<(m.compile v).body.width
  · rw [if_pos h,dif_pos (by rwa [Word.length])]
    exact Word.in_range _ j h
  rw [if_neg h,dif_neg (by rwa [Word.length]),Word.length]

theorem orbit (v : List Bool) (t : Nat) :
    run (m.install v) t=run (m.explicit.row v) t := by rw [equal]

theorem event (v : List Bool) (d : Detector) :
    d.eventually (m.install v) ↔ d.eventually (m.explicit.row v) := by rw [equal]

def literal (e : Encoding) : Loader where
  left := e.left
  right := e.right
  compile v := ⟨e.start v,Word.lit (e.data v)⟩

theorem recover (e : Encoding) : (literal e).explicit=e := by rfl

theorem preserve (e : Encoding) (v : List Bool) : (literal e).install v=e.row v :=
  equal (literal e) v

theorem correct {C : Type} {next : C → C} {done : C → Prop} {d : Detector}
    (s : Simulation next done d) {c : C} {v : List Bool} (h : s.Rel c (m.install v)) :
    Halts next done c ↔ d.eventually (m.explicit.row v) :=
  (s.correct h).trans (m.event v d)

end Loader
end Rule30.Succinct
