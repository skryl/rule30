import {studies} from "./structure-studies.mjs";

const folders=new Map(studies.map(([id,,,folder])=>[id,folder]));

export function researchPath(id){
  if(/^guide\/[a-z]+$/.test(id))return id+".md";
  const folder=folders.get(id);
  if(!folder)throw new Error("Missing research study "+id);
  return "research/"+folder+"/README.md";
}
