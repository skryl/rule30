import Rule30.DoubleRelayBobbinScriptTypes

/-! A fixed eighteen-state interpreter. Each source instruction has
three unary fields in a read-only finite script. Z counts rows to skip,
so a complete row is passed on every successful decrement of Z. -/
namespace Rule30.DoubleRelay.Bobbin.Script
set_option Elab.async false

inductive PC where
  | seek | skipOp | skipYes | skipNo
  | op0 | op1 | op2 | op3 | op4
  | upX | upY | downX | downY
  | discard | target | add | home | stop
  deriving DecidableEq, Repr

def program : Program PC
  | .seek => .dec .Z .skipOp .op0
  | .skipOp => .read .skipYes .skipOp
  | .skipYes => .read .skipNo .skipYes
  | .skipNo => .read .seek .skipNo
  | .op0 => .read .stop .op1
  | .op1 => .read .upX .op2
  | .op2 => .read .upY .op3
  | .op3 => .read .downX .op4
  | .op4 => .read .downY .stop
  | .upX => .inc .X .target
  | .upY => .inc .Y .target
  | .downX => .dec .X .target .discard
  | .downY => .dec .Y .target .discard
  | .discard => .read .target .discard
  | .target => .read .home .add
  | .add => .inc .Z .target
  | .home => .rewind .seek
  | .stop => .halt

def code : PC → Fin 18
  | .seek => 0 | .skipOp => 1 | .skipYes => 2 | .skipNo => 3
  | .op0 => 4 | .op1 => 5 | .op2 => 6 | .op3 => 7 | .op4 => 8
  | .upX => 9 | .upY => 10 | .downX => 11 | .downY => 12
  | .discard => 13 | .target => 14 | .add => 15 | .home => 16 | .stop => 17

def label (i : Fin 18) : PC :=
  match i.val with
  | 0 => .seek | 1 => .skipOp | 2 => .skipYes | 3 => .skipNo
  | 4 => .op0 | 5 => .op1 | 6 => .op2 | 7 => .op3 | 8 => .op4
  | 9 => .upX | 10 => .upY | 11 => .downX | 12 => .downY
  | 13 => .discard | 14 => .target | 15 => .add | 16 => .home | _ => .stop

theorem inverse (q : PC) : label (code q)=q := by cases q <;> rfl

abbrev Tape := List Bool
abbrev Table (m : Nat) := Fin m → Two.Instr (Fin m)
abbrev State (m : Nat) := Two.Config (Fin m)

def field : Nat → Tape → Tape
  | 0, t => true::t
  | n+1, t => false::field n t

def row (op a b : Nat) (t : Tape) := field op (field a (field b t))

variable {m : Nat}

def emit : Two.Instr (Fin m) → Tape → Tape
  | .halt => row 0 0 0
  | .incX q => row 1 q.val 0
  | .incY q => row 2 q.val 0
  | .decX q r => row 3 q.val r.val
  | .decY q r => row 4 q.val r.val

def tape (p : Table m) : Tape := (List.ofFn p).foldr emit []

def initial (p : Table m) (s : State m) : Config PC := ⟨.seek,s.x,s.y,s.pc.val,tape p⟩

theorem field_length (n : Nat) (t : Tape) : (field n t).length=n+1+t.length := by
  induction n with
  | zero => simp [field,Nat.add_comm]
  | succ n ih => rw [field,List.length_cons,ih];omega

theorem emit_length (q : Two.Instr (Fin m)) (t : Tape) :
    (emit q t).length≤2*m+5+t.length := by
  cases q <;> simp only [emit,row,field_length] <;> omega

theorem tape_length (p : Table m) : (tape p).length≤m*(2*m+5) := by
  have h (w : List (Two.Instr (Fin m))) :
      (w.foldr emit []).length≤w.length*(2*m+5) := by
    induction w with
    | nil => simp
    | cons q w ih =>
      rw [List.length_cons,Nat.succ_mul,List.foldr_cons]
      exact Nat.le_trans (emit_length q _) (by omega)
  simpa only [tape,List.length_ofFn] using h (List.ofFn p)

end Rule30.DoubleRelay.Bobbin.Script
