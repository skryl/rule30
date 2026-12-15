import Rule30.CompassBellBatchTape

/-!
Read the original bit tape. Each six-bit group is a data bit,
a field separator or a record terminator. The reader is used only
for installing the initial row. It never consults an evolved row.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch

def parse : Bits → Bits → Option Bits → Option Inputs
  | [], [], none => some []
  | false::false::false::b::false::false::w, a, o =>
      parse w (b::a) o
  | false::false::false::false::true::false::w, a, none =>
      parse w [] (some a.reverse)
  | false::false::false::false::false::true::w, a, some u =>
      (parse w [] none).map (fun xs => (u,a.reverse)::xs)
  | _, _, _ => none

theorem parse_field (u w a : Bits) (o : Option Bits) :
    parse (field u++w) a o=parse w (u.reverse++a) o := by
  induction u generalizing a with
  | nil => rfl
  | cons b u ih =>
    rw [field,List.append_assoc,List.reverse_cons,List.append_assoc]
    cases b <;> exact ih (_::a)

theorem roundtrip (xs : Inputs) : parse (packet xs) [] none=some xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨u,v⟩ := p
    rw [packet,List.append_assoc,List.append_assoc,parse_field,List.append_nil]
    change parse ((field v++close)++packet xs) [] (some u.reverse.reverse)=_
    rw [List.reverse_reverse,List.append_assoc,parse_field,List.append_nil]
    change (parse (packet xs) [] none).map (fun ys => (u,v.reverse.reverse)::ys)=_
    rw [List.reverse_reverse,ih]
    rfl

theorem injective {xs ys : Inputs} (h : packet xs=packet ys) : xs=ys :=
  Option.some.inj ((roundtrip xs).symm.trans ((congrArg (fun u => parse u [] none) h).trans
    (roundtrip ys)))

def loadPair (xs : Inputs) : Xor.Pair := ⟨false,false,(packet xs).length⟩

def schedule (xs : Inputs) :=
  if xs.isEmpty then [] else loadPair xs::rounds (depth xs) (counts xs)

def install (u : Bits) := schedule ((parse u [] none).getD [])

def code : Encoding := Xor.code install

def source (xs : Inputs) := start (packet xs)
def board (xs : Inputs) := code.row (packet xs)

theorem installed (xs : Inputs) : board xs=Xor.row (schedule xs) := by
  rw [board,code,Xor.installed,install,roundtrip]
  rfl

theorem ready (xs : Inputs) : Xor.Valid (schedule xs) := by
  cases xs with
  | nil => simp [schedule,Xor.Valid]
  | cons p xs =>
    obtain ⟨u,v⟩ := p
    apply (Xor.valid_cons ..).mpr
    refine ⟨?_,valid _ _⟩
    rw [loadPair]
    dsimp
    rw [packet_size]
    omega

theorem match_source (xs : Inputs) : Matches (source xs) (schedule xs) := by
  cases xs with
  | nil => exact .inl ⟨by simp [schedule,Xor.Quiet],exhausted (ps:=[]) (by simp [Small])⟩
  | cons p xs =>
    have q : Xor.Quiet [loadPair (p::xs)] := by simp [Xor.Quiet,loadPair]
    exact (match_rounds _ _ (enough (p::xs))).prepend q (generate _).whole

theorem no_difference (xs : Inputs) :
    Xor.Quiet (schedule xs) ↔ Equal (counts xs) := by
  cases xs with
  | nil => simp [schedule,Xor.Quiet,counts,Equal]
  | cons p xs =>
    change Xor.Quiet (loadPair (p::xs)::rounds _ (counts (p::xs))) ↔ _
    rw [Xor.quiet_cons,quiet _ _ (enough (p::xs))]
    exact and_iff_right rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch
