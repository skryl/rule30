import Rule30.ForwardLoomDrumMount

/-!
The direct cyclic tag source has twenty slots. The first sweep
generates a unary phase prefix, a sentinel and one token per input
symbol. On the second sweep the sentinel either copies or issues
fourteen blank records. The active phases each issue 141 more
records per token, plus one for a match. A record has twenty zeros.
-/
namespace Rule30.ForwardLoom.Drum.Source
abbrev Tape := List Bool

def blanks (n : Nat) := List.replicate n false
def records (n : Nat) := blanks (20*n)
def token (c : Bool) : Tape :=
  [false,false,false,false,false,!c,false,c,false,false,true,false,false,false,false,false,false,false,false,false]
def head (a b : Bool) : Tape :=
  [false,false,a,b,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false]
def raw (c : Bool) : Tape :=
  [false,false,false,false,false,false,false,false,false,false,false,false,false,!c,c,false,false,false,false,false]
def sentinel : Tape := true::blanks 19

def rule : Nat → Tape
  | 0 => sentinel
  | 1 | 19 => records 14
  | 2 => blanks 1
  | 3 => blanks 19
  | 6 => records 1
  | 9 | 11 => records 141
  | 12 => sentinel
  | 13 => token false
  | 14 => token true
  | _ => []

def program : CTS.Program where
  size := 20
  positive := by decide
  rules i := rule i.val

def front (a b : Bool) := a.toNat + 19*b.toNat
def tape (a b : Bool) (w : Tape) := head a b ++ w.flatMap raw
def second (a b : Bool) (w : Tape) := blanks (front a b) ++ (sentinel ++ w.flatMap token)
def first (w : Tape) := 20+20*w.length
def start (a b : Bool) (w : Tape) := first w+front a b+20
def total (a b : Bool) (w : Tape) := start a b w+20*w.length
def index (a b : Bool) (w : Tape) := total a b w+20*loads b w

def unpack : Nat → Tape → Tape
  | 0, _ => []
  | n+1, u => u[14]?.getD false :: unpack n (u.drop 20)
def parse (u : Tape) : Input :=
  ⟨u[2]?.getD false,u[3]?.getD false,unpack (u.length/20-1) (u.drop 20)⟩
def code := encoding parse

theorem length_raw (w : Tape) : (w.flatMap raw).length=20*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.flatMap_cons,List.length_append,ih,show (raw c).length=20 by rfl,List.length_cons];omega

theorem length_token (w : Tape) : (w.flatMap token).length=20*w.length := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.flatMap_cons,List.length_append,ih,
      show (token c).length=20 by rfl,List.length_cons];omega

theorem length (a b : Bool) (w : Tape) : (tape a b w).length=first w := by
  rw [tape,List.length_append,length_raw];rfl

theorem unpacked (w : Tape) : unpack w.length (w.flatMap raw)=w := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.flatMap_cons,List.length_cons,unpack]
    exact congrArg (List.cons c) ih

theorem parsed (a b : Bool) (w : Tape) : parse (tape a b w)=⟨a,b,w⟩ := by
  rw [parse,length,show first w/20-1=w.length by unfold first;omega]
  exact congrArg (fun v => Input.mk a b v) (unpacked w)

theorem row (a b : Bool) (w : Tape) : code.row (tape a b w)=board a b w := by
  rw [code,encoded,parsed]

theorem installed (a b : Bool) (w : Tape) : Mounted (code.row (tape a b w)) a b w := by
  rw [row];exact mounted _ _ _

abbrev Config := CTS.Config program
def cfg (p : Nat) (v : Tape) : Config := ⟨⟨p%20,by change p%20<20;omega⟩,v⟩
def go (x : Config) := iterateSource CTS.next x
def state (a b : Bool) (w : Tape) := go (cfg 0 (tape a b w))

theorem add (s : Config) (u v : Nat) :
    go s (u+v)=go (go s u) v := by
  induction u generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ u ih =>
    rw [Nat.succ_add]
    exact ih (CTS.next s)

theorem congr_cfg {p q : Nat} (u : p%20=q%20) (v : Tape) : cfg p v=cfg q v := by
  unfold cfg
  congr 1;apply Fin.ext;exact u

def emit : Nat → Tape → Tape
  | _, [] => []
  | p, c::w => (if c then rule (p%20) else []) ++ emit (p+1) w

theorem congr_emit {p q : Nat} (u : p%20=q%20) (v : Tape) : emit p v=emit q v := by
  induction v generalizing p q with
  | nil => rfl
  | cons c v ih => rw [emit,emit,u,ih (p:=p+1) (q:=q+1) (by omega)]

theorem join (p : Nat) (v w : Tape) :
    emit p (v++w)=emit p v ++ emit (p+v.length) w := by
  induction v generalizing p with
  | nil => simp [emit]
  | cons c v ih =>
    rw [List.cons_append,emit,emit,ih,List.append_assoc,List.length_cons,
      show p+1+v.length=p+(v.length+1) by omega]

theorem one (p : Nat) (c : Bool) (v : Tape) :
    CTS.next (cfg p (c::v))=cfg (p+1) (v++if c then rule (p%20) else []) := by
  have e : (p%20+1)%20=(p+1)%20 := by omega
  rw [←congr_cfg e]
  cases c
  · rw [if_neg (by decide),List.append_nil];rfl
  rfl

theorem sweep (p : Nat) (v w : Tape) :
    go (cfg p (v++w)) v.length=cfg (p+v.length) (w++emit p v) := by
  induction v generalizing p w with
  | nil => simp [emit,go,iterateSource]
  | cons c v ih =>
    rw [List.length_cons,List.cons_append,show v.length+1=1+v.length by omega,add]
    change go (CTS.next (cfg p (c :: (v ++ w)))) v.length = _
    rw [one,List.append_assoc,ih,emit,List.append_assoc,show p+1+v.length=p+(1+v.length) by omega]

theorem zero_join (m n : Nat) : blanks m ++ blanks n=blanks (m+n) := by
  simp [blanks]

theorem join_records (m n : Nat) : records m ++ records n=records (m+n) := by
  rw [records,records,records,zero_join,Nat.mul_add]

theorem zero_emit (p n : Nat) : emit p (blanks n)=[] := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change emit p (false::blanks n)=[]
    rw [emit];exact ih (p+1)

theorem skip (p n : Nat) (v : Tape) :
    go (cfg p (blanks n++v)) n=cfg (p+n) v := by
  have h := sweep p (blanks n) v
  rw [show (blanks n).length=n by simp [blanks],zero_emit,List.append_nil] at h
  exact h

end Rule30.ForwardLoom.Drum.Source
