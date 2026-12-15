import Rule30.QuickIslandsGroveClock

/-! A single encoder reads the source tape itself. It counts
leading stem blocks, recovers the generation parameter and
loads the flags. The empty tape has its own silent encoding. -/
namespace Rule30.Quick.Islands.Grove

def unpack : Tape → Data
  | _::b::c::_::_::_::_::_::_::_::w =>
    (if b then .toggle else if c then .test else .idle)::unpack w
  | _ => []

def parse : Tape → Nat × Data
  | true::_::_::_::_::w => let a := parse w; (a.1+1,a.2)
  | w => (0,unpack w)

def encode (w : Tape) := if w=[] then [] else
  let a := parse w
  coded (a.1.log2/2) a.2

private def reindex (x : Encoding) : Encoding where
  left := x.left
  right := x.right
  start w := x.start (encode w)
  data w := x.data (encode w)

private theorem reindexed (x : Encoding) (w : Tape) :
    (reindex x).row w=x.row (encode w) := rfl

def code (D : Layout) := reindex D.code

theorem unpacked (w : Data) : unpack (flags w)=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp [flags,flag,unpack,ih]

theorem parsed (n : Nat) (w : Data) : parse (stem n++flags w)=(n,w) := by
  induction n with
  | zero =>
    cases w with
    | nil => rfl
    | cons a w =>
      have b : parse (flags (a::w))=(0,unpack (flags (a::w))) := by cases a <;> rfl
      change parse (flags (a::w))=_
      rw [b,unpacked]
  | succ n ih =>
    change ((parse (stem n++flags w)).1+1,(parse (stem n++flags w)).2)=_
    rw [ih]

theorem nonempty (d : Nat) (w : Data) : input d w≠[] := by
  have a : 0<2^(2*d) := Nat.two_pow_pos _
  intro g
  have h := congrArg List.length g
  rw [input,List.length_append,stem_length,List.length_nil] at h
  omega

theorem encoded (d : Nat) (w : Data) : encode (input d w)=coded d w := by
  rw [encode,if_neg (nonempty _ _),input,parsed]
  have a : (2*2^(2*d)).log2/2=d := by
    rw [Nat.mul_comm,←Nat.pow_succ,Nat.log2_two_pow];omega
  simp only [a]

theorem row_eq (D : Layout) (w : Tape) : (code D).row w=D.install (encode w) :=
  (reindexed D.code w).trans (D.encoding (encode w))

theorem install (D : Layout) (d : Nat) (w : Data) :
    (code D).row (input d w)=D.install (coded d w) := by
  rw [row_eq,encoded]

theorem empty (D : Layout) : ¬watch.eventually ((code D).row []) := by
  rw [row_eq]
  exact D.empty

end Rule30.Quick.Islands.Grove
