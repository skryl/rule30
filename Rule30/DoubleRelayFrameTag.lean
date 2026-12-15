import Rule30.DoubleRelayFramePins

/-!
Four simultaneous samples serve every frame of the same machine.
The first two command pins give the role. The third is an input
literal or a fixed choice between last credit and judgment. The
head bit supplies the current Y low.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold.Frame
open Wire (At Tape site)
open Fixed (Clear)

inductive Role where
  | debit (b : Bool)
  | credit (b : Bool)
  | bias (b : Bool)
  | last
  | judge
  deriving Repr, DecidableEq

def Role.code : Role → Bool × Bool × Bool
  | .debit b => (false,false,b)
  | .credit b => (false,true,b)
  | .bias b => (true,false,b)
  | .last => (true,true,false)
  | .judge => (true,true,true)

def decode : Bool → Bool → Bool → Role
  | false,false,b => .debit b
  | false,true,b => .credit b
  | true,false,b => .bias b
  | true,true,false => .last
  | true,true,true => .judge

def read (x : Row) (s : Int) := decode (x (s-18)) (x (s-40)) (x (s-62))

def adjust (pre : Tape) (u : Bool) := u ^^ mask pre

def tag (a b c : Bool) : Tape :=
  let i := Fixed.digit (adjust [] a)
  let j := Fixed.digit (adjust [i] b)
  let k := Fixed.digit (adjust [i,j] c)
  [i,j,k,k,j,i]

def Role.tagged (r : Role) := tag r.code.1 r.code.2.1 r.code.2.2

theorem mirror (a b c : Bool) :
    Clear [Fixed.digit a,Fixed.digit b,Fixed.digit c,Fixed.digit c,Fixed.digit b,Fixed.digit a] := by
  intro q
  cases a <;> cases b <;> cases c <;> cases q <;> rfl

theorem transparent (r : Role) : Clear r.tagged := mirror _ _ _

variable {m : Nat} {x : Row} {ds pre : Tape} {q a b c : Bool} {r : Role}

theorem adjusted (h : At m x (pre++Fixed.digit (adjust pre a)::ds) q) :
    x (site m (pre++Fixed.digit (adjust pre a)::ds).length+offset pre)=a := by
  rw [pin h,change,adjust]
  cases a <;> cases mask pre <;> rfl

theorem probe (h : At m x (tag a b c++ds) q) :
    let s := site m (tag a b c++ds).length
    x (s-18)=a ∧ x (s-40)=b ∧ x (s-62)=c := by
  let i := Fixed.digit (adjust [] a)
  let j := Fixed.digit (adjust [i] b)
  let k := Fixed.digit (adjust [i,j] c)
  have a0 := adjusted (pre:=[]) (a:=a) (ds:=j::k::k::j::i::ds) h
  have a1 := adjusted (pre:=[i]) (a:=b) (ds:=k::k::j::i::ds) h
  have a2 := adjusted (pre:=[i,j]) (a:=c) (ds:=k::j::i::ds) h
  exact ⟨a0,a1,a2⟩

theorem known (h : At m x (r.tagged++ds) q) :
    read x (site m (r.tagged++ds).length)=r := by
  obtain ⟨u,v,w⟩ := probe (a:=r.code.1) (b:=r.code.2.1) (c:=r.code.2.2) h
  rw [read]
  unfold Role.tagged
  rw [u,v,w]
  cases r <;> rfl

end Rule30.Two.Feedback.Five.Watch.Fold.Frame
