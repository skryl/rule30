import Rule30.PentaSpliceSignalBell
import Rule30.PentaSpliceBellCode

/-! A literal finite input. The data bit is followed by four
truth-table bits and one period of mode-operand pairs. -/
namespace Rule30.Penta.Splice.Signal
open Chime (Source)
set_option Elab.async false

def wordList (u : Source) := List.ofFn fun i : Fin u.r => u.tape.code i.val

def word (u : Source) (d : Bool) := d ::
  u.test (false,false) :: u.test (false,true) ::
  u.test (true,false) :: u.test (true,true) ::
  (wordList u).flatMap (fun z => [z.1,z.2])

def truth (a b c e : Bool) (z : Bool × Bool) :=
  if z.1 then (if z.2 then e else c) else (if z.2 then b else a)

def fromList (w : Program) (h : 0<w.length) (test : Bool × Bool → Bool) : Source where
  tape := ⟨fun j => w[j%w.length]'(Nat.mod_lt _ h)⟩
  r := w.length
  loop := ⟨h,by intro i _;simp only [Nat.add_mod_right]⟩
  test := test

theorem ext {u v : Source} (a : ∀i,u.tape.code i=v.tape.code i)
    (b : u.r=v.r) (c : u.test=v.test) : u=v := by
  cases u with
  | mk w r h t =>
    cases v with
    | mk z s g f =>
      cases w;cases z
      simp only at a b c
      cases b
      cases c
      cases funext a
      rfl

theorem recovered (u : Source) (h : 0<(wordList u).length) :
    fromList (wordList u) h u.test=u := by
  apply ext
  · intro i
    simp only [fromList,wordList,List.getElem_ofFn,List.length_ofFn,u.reduce]
  · simp only [fromList,wordList,List.length_ofFn]
  rfl

theorem test (u : Source) :
    truth (u.test (false,false)) (u.test (false,true))
      (u.test (true,false)) (u.test (true,true))=u.test := by
  funext z
  rcases z with ⟨_|_,_|_⟩ <;> rfl

def length (u : Source) := (spot u 0-5).toNat
def payload (u : Source) (d : Bool) := List.ofFn fun j : Fin (length u) => row u d (13+j.val)
def decode : List Bool → List Bool
  | d::a::b::c::e::w =>
    if h : 0<(Bell.parse w).length then
      payload (fromList (Bell.parse w) h (truth a b c e)) d
    else []
  | _ => []

def code : Encoding where
  left := Bell.west
  right := Bell.blank
  start _ := 13
  data := decode

theorem data (u : Source) (d : Bool) : code.data (word u d)=payload u d := by
  have h : 0<(wordList u).length := by rw [wordList,List.length_ofFn];exact u.loop.1
  simp only [code,word,decode,Bell.parse_flat,dif_pos h,test,recovered]

theorem budget (u : Source) (d : Bool) :
    let l := (code.data (word u d)).length
    12654*u.r+4520≤l ∧ l≤12654*u.r+4662 := by
  rw [data,payload,List.length_ofFn]
  unfold length spot Bell.base Bell.port Rotor.Front.Pair.Compass.Queue.Flare.Pin.place
    Bell.delay periods
  dsimp only
  omega

end Rule30.Penta.Splice.Signal
