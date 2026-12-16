import Rule30.DoubleRelayBobbinWeaveCounterDefs

/-! The cell alphabet has exactly 1280 codes per program state.
Its size is independent of both register values and of the array width. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Counter
set_option Elab.async false

def phaseNumber : Phase → Fin 5
  | .start => 0
  | .check => 1
  | .split => 2
  | .feed => 3
  | .finish => 4

def phaseName (i : Fin 5) : Phase :=
  [.start,.check,.split,.feed,.finish][i.val]'(by exact i.isLt)

variable {m n : Nat} {Q : Type}

private def header (i : Fin n) (p : Phase) : Fin (5*n) :=
  ⟨5*i.val+(phaseNumber p).val,by have := (phaseNumber p).isLt;omega⟩
private def splitHeader (i : Fin (5*n)) : Fin n × Phase :=
  (⟨i.val/5,by omega⟩,phaseName ⟨i.val%5,by omega⟩)

private def pack (i : Fin n) (b : Bool) : Fin (2*n) :=
  ⟨2*i.val+b.toNat,by cases b <;> simp <;> omega⟩
private def unpack (i : Fin (2*n)) : Fin n × Bool :=
  (⟨i.val/2,by omega⟩,decide (i.val%2=1))

private theorem header_left (i : Fin n) (p : Phase) :
    splitHeader (header i p)=(i,p) := by
  have d : (5*i.val+(phaseNumber p).val)%5=(phaseNumber p).val := by
    have := (phaseNumber p).isLt;omega
  have u : (5*i.val+(phaseNumber p).val)/5=i.val := by
    have := (phaseNumber p).isLt;omega
  have v : (⟨(header i p).val%5,by omega⟩ : Fin 5)=phaseNumber p := Fin.ext d
  rw [splitHeader,v,show phaseName (phaseNumber p)=p by cases p <;> rfl]
  exact Prod.ext (Fin.ext u) rfl

private theorem header_right (i : Fin (5*n)) :
    header (splitHeader i).1 (splitHeader i).2=i := by
  have h (p : Fin 5) : phaseNumber (phaseName p)=p := by decide +revert
  apply Fin.ext
  simp only [header,splitHeader,h]
  omega

private theorem pack_left (i : Fin n) (b : Bool) : unpack (pack i b)=(i,b) := by
  apply Prod.ext
  · apply Fin.ext
    cases b <;> simp [pack,unpack] <;> omega
  cases b <;> simp [pack,unpack] <;> omega

private theorem pack_right (i : Fin (2*n)) : pack (unpack i).1 (unpack i).2=i := by
  apply Fin.ext
  by_cases h : i.val%2=1 <;> simp [pack,unpack,h] <;> omega

def code (f : Q → Fin n) (s : Cell Q) : Fin (1280*n) :=
  let i := header (f s.pc) s.phase
  let j := pack (pack (pack (pack i s.x) s.y) s.first) s.middle
  let k := pack (pack (pack (pack j s.active) s.digit) s.test.1) s.test.2
  ⟨k.val,by have := k.isLt;omega⟩

def decode (i : Fin (1280*n)) : Cell (Fin n) :=
  let j : Fin (2*(2*(2*(2*(2*(2*(2*(2*(5*n))))))))) := ⟨i.val,by omega⟩
  let u := unpack j
  let v := unpack u.1
  let w := unpack v.1
  let a := unpack w.1
  let b := unpack a.1
  let c := unpack b.1
  let d := unpack c.1
  let e := unpack d.1
  let t := splitHeader e.1
  ⟨t.1,t.2,e.2,d.2,c.2,b.2,a.2,w.2,(v.2,u.2)⟩

private theorem eta (i : Fin n) (z : i.val<n) : (⟨i.val,z⟩ : Fin n)=i := rfl

theorem decoded (f : Q → Fin n) (s : Cell Q) :
    decode (code f s)=⟨f s.pc,s.phase,s.x,s.y,s.first,s.middle,s.active,s.digit,s.test⟩ := by
  simp only [decode,code,eta,pack_left,header_left]

theorem injective {f : Q → Fin n} (inj : ∀x y,f x=f y → x=y)
    (x y : Cell Q) (h : code f x=code f y) : x=y := by
  have a := congrArg decode h
  rw [decoded,decoded] at a
  cases x
  cases y
  simp only [Cell.mk.injEq] at a ⊢
  exact ⟨inj _ _ a.1,a.2⟩

theorem decode_code (s : Cell (Fin n)) : decode (code id s)=s := decoded id s

theorem code_decode (i : Fin (1280*n)) : code id (decode i)=i := by
  apply Fin.ext
  simp only [decode,code,id,header_right,pack_right]

end Rule30.DoubleRelay.Bobbin.Weave.Counter
