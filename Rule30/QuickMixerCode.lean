import Rule30.QuickMixerTail

/-!
One encoding for all finite programs and data. The two bit command
codes are 00 for sample, 01 for emit and 10 for clear. The terminator
11 is followed by the input bits and the saved suffix.
-/
namespace Rule30.Quick.Seven.Mixer
open Jump (saved)

def packet : List Op → List Bool → List Bool
  | [], w => true::true::w
  | .sample::p, w => false::false::packet p w
  | .emit::p, w => false::true::packet p w
  | .clear::p, w => true::false::packet p w

def parse : List Bool → List Op × List Bool
  | true::true::w => ([],w)
  | false::false::w => (.sample::(parse w).1,(parse w).2)
  | false::true::w => (.emit::(parse w).1,(parse w).2)
  | true::false::w => (.clear::(parse w).1,(parse w).2)
  | w => ([],w)

theorem decode (p : List Op) (w : List Bool) : parse (packet p w)=(p,w) := by
  induction p with
  | nil => rfl
  | cons o p ih => cases o <;> rw [packet,parse,ih]

def template (p : List Op) := encoding (tape p) (margin p.length) 2145 (by decide)

def codebook : Encoding where
  left := ⟨List.ofFn (fun i : Fin 2145 => Lifetime.background i.val),
    by rw [List.length_ofFn];decide⟩
  right := ⟨[false],by decide⟩
  start w := (template (parse w).1).start (parse w).2
  data w := (template (parse w).1).data (parse w).2

theorem align (p : List Op) (i : Nat) :
    codebook.left.read i=(template p).left.read i := by
  simp only [codebook,template,encoding,Period.read,List.get_eq_getElem,List.length_ofFn,
    List.getElem_ofFn]
  exact (pinned p _).symm

private theorem same (e f : Encoding) (u w : List Bool)
    (s : e.start u=f.start w) (d : e.data u=f.data w)
    (l : ∀ i, e.left.read i=f.left.read i) (r : e.right=f.right) :
    e.row u=f.row w := by
  funext i
  rw [Encoding.row,Encoding.row,s,d,l,r]

theorem assemble (p : List Op) (w : List Bool) :
    codebook.row (packet p w)=body (tape p) w := by
  have s : codebook.start (packet p w)=(template p).start w := by
    simp only [codebook,decode]
  have d : codebook.data (packet p w)=(template p).data w := by
    simp only [codebook,decode]
  rw [←layout (fixed p) (by decide)]
  change _=(template p).row w
  exact same _ _ _ _ s d (align p) rfl

theorem compile (p : List Op) (a b c : Bool) (w : List Bool) :
    let u := packet p (a::b::c::w)
    let z := codebook.row u
    z=seed (tape p) a b c (saved w) ∧ Finite p z ∧ value z 0=a ∧
    (codebook.data u).length=margin p.length+168+w.length := by
  dsimp only
  rw [assemble]
  have s := (loaded a b c (saved w)).1
  refine ⟨rfl,finite p s,(start _ s).2.2.1,?_⟩
  simp only [codebook,decode,template,encoding,List.length_ofFn]
  rfl

end Rule30.Quick.Seven.Mixer
